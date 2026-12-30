"""Check a resume ZIP in place. Optionally fill the PGF gap in legacy copies."""
import argparse
import hashlib
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import zipfile

MANIFEST = "paper_updates/SHA256SUMS"
PGF = "paper_updates/original/0242/build/tex/runtime/generic/pgf/"
ROOTS = ("README.md", "MAINTENANCE.md", ".github", "tools", "paper_updates",
         "openai_math/lean_zh", "openai_math/math_translation/translated",
         "openai_math/math_translation/qa", "openai_math/math_translation/source_catalog",
         "openai_math/handoff_state.json", "openai_math/README_接续说明.txt")


def included(name):
    # Some authors vendor TeX sources under e.g. build/tex/runtime/.
    if name.startswith(("runtime/", "paper_updates/runtime/")):
        return False
    if set(PurePosixPath(name).parts) & {"__pycache__", ".lake", ".git"}:
        return False
    return not (name.startswith("openai_math/math_translation/") and name.endswith((".pdf", ".zip")))


def tracked_blobs(commit, cwd=None):
    """Return file identities at a fixed commit without consulting the index."""
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise ValueError("expected a full commit ID")
    raw = subprocess.check_output(["git", "ls-tree", "-rz", commit, "--", *ROOTS], cwd=cwd)
    files = {}
    for entry in raw.rstrip(b"\0").split(b"\0"):
        meta, name = entry.decode("utf8").split("\t", 1)
        if not included(name):
            continue
        mode, kind, oid = meta.split()
        if mode not in ("100644", "100755") or kind != "blob" or name in files:
            raise ValueError(f"unexpected tracked entry {name}")
        files[name] = oid
    if MANIFEST not in files:
        raise ValueError("paper manifest absent from commit")
    return files


def inspect(path, expected_commit=None, expected_names=None, allow_pgf_gap=False,
            *, compare_git=False, cwd=None):
    """Check the archive itself, including all tracked files named in its manifest."""
    with zipfile.ZipFile(path) as z:
        names = set(z.namelist())
        if len(names) != len(z.namelist()):
            raise ValueError("duplicate ZIP member")
        for name in names:
            parts = name.split("/")
            if any(part in ("", ".", "..") for part in parts) or "\\" in name or ":" in name:
                raise ValueError(f"unsafe member name {name}")
            if not included(name):
                raise ValueError(f"generated file {name}")
        if expected_names is not None and names != set(expected_names) | {"SOURCE_COMMIT.txt"}:
            raise ValueError("archive inventory differs from the tracked resume files")
        commit = z.read("SOURCE_COMMIT.txt").decode("ascii").strip()
        if not re.fullmatch(r"[0-9a-f]{40}", commit) or (expected_commit and commit != expected_commit):
            raise ValueError("unexpected source commit")
        if compare_git:
            if not expected_commit or allow_pgf_gap:
                raise ValueError("Git comparison requires a pinned commit and a complete archive")
            blobs = tracked_blobs(expected_commit, cwd)
            if names != set(blobs) | {"SOURCE_COMMIT.txt"}:
                raise ValueError("archive inventory differs from source commit")
            if z.read("SOURCE_COMMIT.txt") != (expected_commit + "\n").encode("ascii"):
                raise ValueError("unexpected source marker bytes")
        manifest = {}
        for line in z.read(MANIFEST).decode("utf8").splitlines():
            digest, relative = line.split("  ", 1)
            name = "paper_updates/" + relative
            if name in manifest or not re.fullmatch(r"[0-9a-f]{64}", digest):
                raise ValueError(f"invalid checksum entry {name}")
            manifest[name] = digest
        if not manifest:
            raise ValueError("empty checksum list")
        missing = set(manifest) - names
        if missing and not (allow_pgf_gap and len(missing) == 55
                            and all(name.startswith(PGF) for name in missing)):
            raise ValueError(f"missing {len(missing)} files including {min(missing)}")
        if {name for name in names if name.startswith("paper_updates/")} - {MANIFEST} - set(manifest):
            raise ValueError("unlisted paper files in ZIP")
        for name in sorted(names):
            blob = digest = None
            if compare_git and name != "SOURCE_COMMIT.txt":
                size = z.getinfo(name).file_size
                blob = hashlib.sha1(f"blob {size}\0".encode("ascii"))
            if name in manifest:
                digest = hashlib.sha256()
            with z.open(name) as f:
                # Read through EOF for CRC even when checking two other identities.
                while block := f.read(1024 * 1024):
                    if blob is not None:
                        blob.update(block)
                    if digest is not None:
                        digest.update(block)
            if digest is not None and digest.hexdigest() != manifest[name]:
                raise ValueError(f"SHA-256 mismatch {name}")
            if blob is not None and blob.hexdigest() != blobs[name]:
                raise ValueError(f"Git blob mismatch {name}")
        if compare_git:
            print(f"{len(blobs)} Git blobs matched the pinned source commit")
        print(f"{path}: {commit}, {len(names)} members, {len(manifest)-len(missing)} hashes checked")
        return {name: manifest[name] for name in sorted(missing)}


def repair(path, output, checkout):
    """Create a new copy using only the 55 verifiable files from the public source tree."""
    missing = inspect(path, allow_pgf_gap=True)
    if not missing:
        raise ValueError("ZIP already complete")
    root = (checkout / PGF).resolve(strict=True)
    additions = {}
    for name, expected in missing.items():
        source = (checkout / name).resolve(strict=True)
        if not source.is_relative_to(root) or source.relative_to(root).as_posix() != name[len(PGF):]:
            raise ValueError(f"unexpected path {name}")
        data = source.read_bytes()
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError(f"wrong source bytes {name}")
        additions[name] = data
    with path.open("rb") as src, output.open("xb") as dst:
        shutil.copyfileobj(src, dst)
    with zipfile.ZipFile(output, "a", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, data in additions.items():
            z.writestr(name, data)
    inspect(output)
    with output.open("rb") as f:
        print("SHA-256", hashlib.file_digest(f, "sha256").hexdigest(), output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("zip", type=Path)
    parser.add_argument("--repair-to", type=Path, help="new ZIP path, for the 0242 PGF omission only")
    parser.add_argument("--compare-git", metavar="COMMIT", help="check all files against a local Git commit")
    args = parser.parse_args()
    if args.compare_git is not None and args.repair_to:
        parser.error("verify the complete archive separately from repair")
    if args.repair_to:
        repair(args.zip, args.repair_to, Path(__file__).resolve().parents[1])
    else:
        inspect(args.zip, expected_commit=args.compare_git, compare_git=args.compare_git is not None)

