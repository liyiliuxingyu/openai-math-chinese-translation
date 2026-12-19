"""Check a resume ZIP in place. Optionally fill the PGF gap in legacy copies."""
import argparse
import hashlib
from pathlib import Path, PurePosixPath
import re
import shutil
import zipfile

MANIFEST = "paper_updates/SHA256SUMS"
PGF = "paper_updates/original/0242/build/tex/runtime/generic/pgf/"


def included(name):
    # Some authors vendor TeX sources under e.g. build/tex/runtime/.
    if name.startswith(("runtime/", "paper_updates/runtime/")):
        return False
    if set(PurePosixPath(name).parts) & {"__pycache__", ".lake", ".git"}:
        return False
    return not (name.startswith("openai_math/math_translation/") and name.endswith((".pdf", ".zip")))


def inspect(path, expected_commit=None, expected_names=None, allow_pgf_gap=False):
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
            with z.open(name) as f:
                if name in manifest:
                    if hashlib.file_digest(f, "sha256").hexdigest() != manifest[name]:
                        raise ValueError(f"SHA-256 mismatch {name}")
                else:
                    # Read through EOF for the CRC of every file outside the paper manifest.
                    while f.read(1024 * 1024):
                        pass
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
    args = parser.parse_args()
    if args.repair_to:
        repair(args.zip, args.repair_to, Path(__file__).resolve().parents[1])
    else:
        inspect(args.zip)

