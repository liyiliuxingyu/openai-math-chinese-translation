"""Read raw files at the verified GitHub main commit and compare with the local release and QA."""
import argparse
import concurrent.futures
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.parse import quote


RAW = "https://raw.githubusercontent.com/liyiliuxingyu/openai-math-chinese-translation/"
PIN = "4eaee87548250b2682affda7d05d947c05554bae"
ROOT = "openai_math/"
MT = ROOT + "math_translation/"


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def head(repo):
    sha, ref = git(repo, "ls-remote", "--exit-code", "origin", "refs/heads/main").decode().split()
    if ref != "refs/heads/main":
        raise ValueError("Unexpected remote branch")
    return sha


def read(repo, sha, path):
    return json.loads(git(repo, "show", sha + ":" + path))


def names(data):
    return [name.decode("utf-8") for name in data.split(b"\0") if name]


def digests(repo, sha, name):
    with tempfile.TemporaryFile() as download:
        subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location", "--retry", "3",
                        "--retry-all-errors", "--connect-timeout", "20", "--max-time", "240",
                        RAW + sha + "/" + quote(name, safe="/")], stdout=download, check=True)
        size = download.tell()
        download.seek(0)
        remote = hashlib.file_digest(download, "sha256").hexdigest()
    command = ["git", "-C", str(repo), "cat-file", "blob", sha + ":" + name]
    with subprocess.Popen(command, stdout=subprocess.PIPE) as proc:
        local = hashlib.file_digest(proc.stdout, "sha256").hexdigest()
        if proc.wait():
            raise ValueError("Missing local Git blob " + name)
    if local != remote:
        raise ValueError(f"{name}: local {local} / remote {remote}")
    return remote, size


def verify(repo, base, target, first, last, workers):
    if not all(re.fullmatch("[0-9a-f]{40}", sha) for sha in (base, target)):
        raise ValueError("Use two full immutable commits")
    if head(repo) != target:
        raise ValueError("Remote main moved; reread its current continuation")
    if subprocess.run(["git", "-C", str(repo), "merge-base", "--is-ancestor", base, target]).returncode:
        raise ValueError("Base commit is not an ancestor of target")
    before = read(repo, base, ROOT + "handoff_state.json")
    after = read(repo, target, ROOT + "handoff_state.json")
    if (before["next_index"] != first or after["completed_indices"] != list(range(1, last + 1))
            or after["next_index"] != last + 1 or after["source_commit"] != PIN or after["catalog_total"] != 721):
        raise ValueError("Stored project continuity differs from the requested batch")
    changed = names(git(repo, "diff", "--name-only", "--no-renames", "--diff-filter=ACMRT", "-z", base, target))
    deleted = names(git(repo, "diff", "--name-only", "--no-renames", "--diff-filter=D", "-z", base, target))
    inventory = set(names(git(repo, "ls-tree", "--name-only", "-rz", target)))
    if not set(changed) <= inventory or set(deleted) & inventory:
        raise ValueError("Changed/deleted files and the published commit tree disagree")
    paths = set(changed)
    expected = {}

    def bind(path, digest):
        if not re.fullmatch("[0-9a-f]{64}", digest) or (path in expected and expected[path] != digest):
            raise ValueError("Conflicting digest for " + path)
        paths.add(path)
        expected[path] = digest

    registry_path = MT + "publication_manifest.json"
    reg = read(repo, target, registry_path)
    if [p["sequence"] for p in reg["papers"]] != list(range(1, last + 1)):
        raise ValueError("Publication registry has a gap")
    paths.update([ROOT + "handoff_state.json", ROOT + "project_manifest.json", registry_path,
                  ROOT + "README_接续说明.txt", ROOT + "新对话接续提示词.txt", MT + "progress.json",
                  ROOT + "output/OpenAI_math_全库翻译进度_721篇.json", MT + "source_catalog/catalog.json"])
    bind(ROOT + reg["combined"]["path"], reg["combined"]["sha256"])
    for index in range(first, last + 2):
        qa = MT + f"qa/{index:04d}/"
        paths.update(name for name in inventory if name.startswith(qa))
        provenance = read(repo, target, qa + "source_provenance.json")
        if provenance["source_commit"] != PIN or provenance["index"] != index:
            raise ValueError("Source provenance mismatch for " + str(index))
        for source in provenance["source_files"]:
            bind(ROOT + source["path"], source["sha256"])
        if index == last + 1:
            break
        report = read(repo, target, qa + "release_review.json")
        paper = reg["papers"][index - 1]
        if (report["source_commit"] != PIN or report["index"] != index or not report["complete"]
                or not report["compiled"] or report["pdf_sha256"] != paper["sha256"]
                or report["pages"] != paper["pages"]):
            raise ValueError("Final review does not match single PDF for " + str(index))
        bind(ROOT + paper["path"], paper["sha256"])
        translated = MT + f"translated/{index:04d}/"
        for file, sha in report["translations_sha256"].items():
            bind(translated + file, sha)
        paths.update(name for name in inventory if name.startswith(translated))
    if not paths <= inventory:
        raise ValueError("Declared paths missing from Git tree: " + str(sorted(paths - inventory)))
    results = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        jobs = {pool.submit(digests, repo, target, name): name for name in sorted(paths)}
        for job in concurrent.futures.as_completed(jobs):
            name = jobs[job]
            sha, size = job.result()
            if name in expected and expected[name] != sha:
                raise ValueError(f"Remote contents differ from recorded release QA: {name}")
            results[name] = {"sha256": sha, "size": size}
    if head(repo) != target:
        raise ValueError("Remote main advanced during the checks; the pinned downloads still address the earlier commit")
    return dict(result="pass", base=base, verified_main=target, first=first, last=last, next_index=last + 1,
                changed_paths=len(changed), deleted_paths=deleted, downloaded_files=len(results),
                downloaded_bytes=sum(r["size"] for r in results.values()), files=dict(sorted(results.items())))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", required=True, type=Path)
    p.add_argument("--base", required=True)
    p.add_argument("--target", required=True)
    p.add_argument("--first", required=True, type=int)
    p.add_argument("--last", required=True, type=int)
    p.add_argument("--workers", type=int, default=6)
    p.add_argument("--report", type=Path)
    a = p.parse_args()
    result = verify(a.repo, a.base, a.target, a.first, a.last, a.workers)
    if a.report:
        a.report.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k:v for k,v in result.items() if k != "files"}, ensure_ascii=False))
