#!/usr/bin/env python3
"""Prepare one verified translation on a new candidate branch based on current origin/main.

Run this script from the staging branch, outside its managed openai_math directory.
Requires Git, Python 3.10+ and PyMuPDF. The repository's verify_project.py and
tools/rebuild_combined.py are taken from the latest main. The input refs are
full immutable commit IDs, and may all be different. No action runs at import.

Example (replace the three placeholders with full commit IDs):
  python tools/prepare_release_candidate.py --index 74 --title '中文题名' \
    --tex-commit TEX_SHA --pdf-commit PDF_SHA --review-commit QA_SHA

The default leaves only a local release-candidate/* branch. --push-candidate
additionally publishes that branch without force. The script never updates main.
For an offline upstream checkout, pass --upstream-git /path/to/openai-math.git.
"""
import argparse
import datetime
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile

import fitz


PIN = "4eaee87548250b2682affda7d05d947c05554bae"
PROJECT = "openai_math"
MT = "math_translation"
CAT = MT + "/source_catalog/catalog.json"
PROGRESS = MT + "/progress.json"
PUBLICATION = MT + "/publication_manifest.json"
SNAPSHOT = "output/OpenAI_math_全库翻译进度_721篇.json"
UPSTREAM = "https://github.com/openai/math.git"
PREPARED = "source_downloaded_pending_translation"
HEX40 = re.compile(r"[0-9a-f]{40}")
HEX64 = re.compile(r"[0-9a-f]{64}")


def require(test, message):
    if not test:
        raise ValueError(message)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *map(str, args)])


def git_text(repo, *args):
    return git(repo, *args).decode("utf-8").strip()


def remote_main(repo):
    line = git_text(repo, "ls-remote", "--exit-code", "origin", "refs/heads/main")
    sha, ref = line.split()
    require(ref == "refs/heads/main" and HEX40.fullmatch(sha), "Invalid remote main")
    return sha


def obtain_commit(repo, sha, remote="origin"):
    require(HEX40.fullmatch(sha), "Expected an immutable 40-character commit ID")
    local = subprocess.run(["git", "-C", str(repo), "cat-file", "-e", sha + "^{commit}"],
                           stderr=subprocess.DEVNULL).returncode == 0
    if not local:
        options = ["--no-tags"]
        filtered = subprocess.run(["git", "-C", str(repo), "config", "--get",
                                   "remote." + remote + ".promisor"], capture_output=True, text=True)
        if filtered.stdout.strip() == "true":
            options += ["--depth=1", "--filter=blob:none"]
        git(repo, "fetch", *options, remote, sha)
    require(git_text(repo, "rev-parse", sha + "^{commit}") == sha, "Commit mismatch")


def tree(repo, ref, directory):
    output = git(repo, "ls-tree", "-rz", ref + ":" + directory)
    result = {}
    for record in output.split(b"\0"):
        if not record:
            continue
        header, path = record.split(b"\t", 1)
        mode, kind, sha = header.decode().split()
        name = relpath(path.decode("utf-8"))
        require(kind == "blob" and mode in {"100644", "100755"}, "Unsupported tree entry: " + name)
        result[name] = sha
    require(result, "Empty directory: " + directory)
    return result


def relpath(value):
    p = PurePosixPath(value)
    require(value and not p.is_absolute() and value == str(p)
            and not any(s in {".", "..", ".git"} for s in p.parts)
            and "\\" not in value, "Unsafe path: " + str(value))
    return str(p)


def sha256(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def put_blob(repo, oid, target, expected_sha256=None, replace=False):
    data = git(repo, "cat-file", "blob", oid)
    require(hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == oid,
            "Git blob mismatch: " + str(target))
    digest = hashlib.sha256(data).hexdigest()
    if expected_sha256 is not None:
        require(digest == expected_sha256, "Reviewed file mismatch: " + str(target))
    if target.exists():
        if sha256(target) == digest:
            return digest
        require(replace, "Conflicting pre-existing file: " + str(target))
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    return digest


def prepare_original(upstream, root, row):
    number, directory = row["sequence"], relpath(row["source_dir"])
    local = f"{MT}/original/{number:04d}"
    expected = {}
    for item in row["source_files"]:
        prefix = directory + "/"
        require(item["type"] == "blob" and item["path"].startswith(prefix), "Catalog source path")
        name = relpath(item["path"][len(prefix):])
        require(name not in expected, "Duplicate catalog file")
        expected[name] = item["sha"]
    require(row["source_commit"] == PIN and tree(upstream, PIN, directory) == expected,
            f"Fixed upstream tree differs from the catalog for {number}")
    records = []
    for name, oid in sorted(expected.items()):
        rel = local + "/" + name
        records.append({"path": rel, "git_blob_sha": oid, "sha256": put_blob(upstream, oid, root / rel)})
    pdf_rel = PurePosixPath(row["pdf_path"]).relative_to(directory).as_posix()
    require(pdf_rel in expected, "Missing catalog PDF")
    entries = [name for name in expected if name.endswith(".tex")
               and re.search(r"(?m)^\s*\\documentclass(?:\[|\{)", (root / local / name).read_text("utf-8"))]
    if "build/main.tex" in entries:
        entry = "build/main.tex"
    else:
        require(len(entries) == 1, f"Cannot identify a unique entrypoint for paper {number}: {entries}")
        entry = entries[0]
    entrytext = (root / local / entry).read_text("utf-8").splitlines()
    matches = [(i, "摘要开头") for i, line in enumerate(entrytext, 1)
               if re.match(r"\s*\\begin\{abstract\}", line)]
    if not matches:
        matches = [(i, "正文入口") for i, line in enumerate(entrytext, 1)
                   if re.match(r"\s*\\begin\{document\}", line)]
    require(matches, "No source entrypoint line")
    line, where = matches[0]
    provenance = dict(index=number, title_en=row["title_en"], source_commit=PIN, source_dir=local,
                      source_repo_dir=directory, source_repo_pdf=row["pdf_path"],
                      source_entrypoint=f"{local}/{entry}", source_pdf=f"{local}/{pdf_rel}",
                      source_file_count=len(records), source_prepared=True, source_files=records,
                      git_tree_and_fixed_catalog_verified=True, source_pdf_sha256=sha256(root / local / pdf_rel))
    path = root / MT / "qa" / f"{number:04d}" / "source_provenance.json"
    if path.exists():
        existing = read(path)
        require(all(existing.get(k) == v for k, v in provenance.items()),
                "Existing original provenance differs from fixed upstream")
    else:
        write(path, provenance)
    return provenance, f"{entry} 第 {line} 行，{where}"


def read_review(repo, args):
    path = f"{PROJECT}/{MT}/qa/{args.index:04d}/release_review.json"
    result = subprocess.run(["git", "-C", str(repo), "show", args.review_commit+":"+path],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    require(result.returncode == 0, f"Final review missing at {args.review_commit}:{path}")
    review = json.loads(result.stdout)
    require(review["index"] == args.index and review["source_commit"] == PIN,
            "Review manuscript or upstream mismatch")
    require(review.get("translation_commit", review.get("tex_commit")) == args.tex_commit,
            "Review must name the exact editable source commit")
    require(all(review.get(field) is True for field in ("complete", "compiled", "all_pages_visually_reviewed")),
            "Final review is incomplete")
    require(review["visual_review"]["sha256"] == review["pdf_sha256"] and HEX64.fullmatch(review["pdf_sha256"]),
            "Visual review must bind the final PDF")
    require(int(review.get("formulas_checked", 0)) > 0 and "citation_groups_checked" in review
            and "cross_reference_occurrences_checked" in review, "Expected recorded formula and reference checks")
    return review


def review_and_copy(repo, root, args, original):
    n = args.index
    texdir, qadir = f"{MT}/translated/{n:04d}", f"{MT}/qa/{n:04d}"
    report_name = "release_review.json"
    qa = tree(repo, args.review_commit, f"{PROJECT}/{qadir}")
    require(report_name in qa, "Release review missing")
    review = args.review
    require(review["source_pdf_sha256"] == original["source_pdf_sha256"], "Original PDF fingerprint mismatch")
    files = review["translations_sha256"]
    sources = tree(repo, args.tex_commit, f"{PROJECT}/{texdir}")
    sources.pop("main.pdf", None)
    require("main.tex" in files and set(sources) == set(files), "Reviewed editable file inventory mismatch")
    local_sources = root / texdir
    existing = ({p.relative_to(local_sources).as_posix() for p in local_sources.rglob("*")
                 if p.is_file()} if local_sources.exists() else set())
    require(existing <= set(files), "Unexpected pre-existing translation files; reconcile the working draft")
    changed_draft = any(sha256(local_sources / name) != files[name] for name in existing)
    if changed_draft:
        git(repo, "merge-base", "--is-ancestor", args.base, args.tex_commit)
    for name, oid in sources.items():
        require(HEX64.fullmatch(files[name]), "Invalid source digest: " + name)
        put_blob(repo, oid, root / texdir / name, files[name], replace=True)
    for name, oid in qa.items():
        # The source provenance was independently reconstructed from the fixed tree.
        if name == "source_provenance.json":
            continue
        put_blob(repo, oid, root / qadir / name, replace=(name == report_name))
    pdf_input = args.pdf_path or f"{PROJECT}/{texdir}/main.pdf"
    pdf_oid = git_text(repo, "rev-parse", args.pdf_commit + ":" + relpath(pdf_input))
    file = f"{n:03d}_{args.title}_中文全译.pdf"
    path = root / "output" / file
    put_blob(repo, pdf_oid, path, review["pdf_sha256"])
    with fitz.open(root / original["source_pdf"]) as en, fitz.open(path) as zh:
        require(len(en) == review["upstream_pdf_pages"] and len(zh) == review["pages"] > 0, "PDF page mismatch")
    evidence = {"upstream_commit": PIN, "translation_commit": args.tex_commit,
                "pdf_commit": args.pdf_commit, "pdf_input_path": pdf_input, "pdf_blob": pdf_oid,
                "review_commit": args.review_commit, "release_review_blob": qa[report_name],
                "main_parent": args.base, "pdf_sha256": review["pdf_sha256"]}
    write(root / qadir / "publication_inputs.json", evidence)
    return review, path, qadir + "/" + report_name


def pdf_record(root, path):
    with fitz.open(path) as doc:
        internal = external = 0
        for page in doc:
            for link in page.get_links():
                if link["kind"] == fitz.LINK_URI:
                    external += 1
                else:
                    require(link["kind"] in (fitz.LINK_GOTO, fitz.LINK_NAMED)
                            and 0 <= link.get("page", -1) < len(doc), "Invalid internal PDF link")
                    internal += 1
        return dict(path=path.relative_to(root).as_posix(), filename=path.name, pages=len(doc),
                    bookmarks=len(doc.get_toc()), internal_links=internal, external_links=external,
                    sha256=sha256(path))


def volume(root, previous, current, n, title):
    old = root / relpath(previous["path"])
    require(sha256(old) == previous["sha256"], "Previous combined PDF fingerprint mismatch")
    target = root / "output" / f"OpenAI_math_中文全译_第001至{n:03d}篇_合订本.pdf"
    require(not target.exists(), "Combined output already present; reconcile before preparing")
    spec = importlib.util.spec_from_file_location("cumulative", root / "tools/rebuild_combined.py")
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    # The project's merger immediately reopens the result and checks every page's
    # text, size, bookmarks and URI/GOTO link geometry, locations and targets.
    count = helper.merge(old, current, n, title, target)
    combined = pdf_record(root, target)
    require(combined["pages"] == count, "Combined post-merge count mismatch")
    return combined


def replace_once(text, pattern, value):
    new, count = re.subn(pattern, lambda _: value, text, flags=re.MULTILINE)
    require(count == 1, "Unexpected handoff text format: " + pattern)
    return new


def handoff_text(root, n, title, single, combined, following, location, timestamp):
    progress = (f"已完成第 001–{n:03d} 篇，剩余 {721-n} 篇。第 {n:03d} 篇 "
                f"{single['pages']} 页，最新合订本 {combined['pages']} 页。")
    next_line = (f"第 {n+1:03d} 篇 {following['title_en']} 的 {following['source_file_count']} "
                 f"个英文原文件已与固定目录逐个核对，见 {following['source_dir']}。")
    for name in ("README_接续说明.txt", "新对话接续提示词.txt"):
        path = root / name
        text = path.read_text(encoding="utf-8")
        text = replace_once(text, r"^已完成第 001–\d+ 篇[^\n]*$", progress)
        text = replace_once(text, r"^第 \d+ 篇终审记录见 [^\n]+$",
                            f"第 {n:03d} 篇终审记录见 {MT}/qa/{n:04d}/release_review.json。")
        text = replace_once(text, r"^第 \d+ 篇 .+? 个英文原文件已与固定目录逐个核对，见 .+。$", next_line)
        text = replace_once(text, r"^接续位置为 [^\n]+$", f"接续位置为 {location}。")
        if name.startswith("README"):
            text = replace_once(text, r"^OpenAI math 全文中文翻译工程接续说明（[^）]+）$",
                                f"OpenAI math 全文中文翻译工程接续说明（{timestamp[:10]}）")
            text = replace_once(text, r"^第 \d+ 篇完整译本见 [^\n]+$", f"第 {n:03d} 篇完整译本见 {single['path']}。")
            text = replace_once(text, r"^最新合订本见 [^\n]+$", f"最新合订本见 {combined['path']}。")
        path.write_text(text, encoding="utf-8")


def update_state(root, args, state, catalog, source, next_source, next_location, review, report, single, combined):
    n, title = args.index, args.title
    now = datetime.datetime.now(datetime.timezone.utc).replace(microsecond=0).isoformat()
    current, nxt = catalog[n-1], catalog[n]
    progress, snapshot, publication = (read(root / path) for path in (PROGRESS, SNAPSHOT, PUBLICATION))
    require(publication["papers"][-1]["sequence"] == n-1 and publication == snapshot["deliverables"],
            "Delivery histories differ before release")
    ids = list(range(1, n+1))
    completed = dict(status="complete", title_zh=title, original_pages=review["upstream_pdf_pages"],
                     translated_pages=single["pages"], output_pdf=single["path"])
    validation = dict(compiled=True, visual_review=True, complete_document=True, math_and_references_checked=True,
                      independent_proof_verification=review.get("independent_proof_verification", False), report=report)
    for row in (current, snapshot["papers"][n-1]):
        require(row["sequence"] == n and row["status"] != "complete", "Current catalog row conflict")
        row.update(completed)
        row.pop("next_source_location", None)
    current.update(completed_utc=now, validation=validation)
    for row in (nxt, snapshot["papers"][n]):
        require(row["sequence"] == n+1 and row["status"] in ("pending", PREPARED),
                "Next manuscript already has progress; preserve its actual continuation before advancing")
        row.update(status=PREPARED, next_source_location=next_location)
    paper = dict(sequence=n, title_zh=title, **single)
    publication["papers"].append(paper)
    publication["previous_combined"].append(publication["combined"])
    publication["combined"] = combined
    shared = dict(finished_papers=n, active_batch=[n+1], next_sequence=n+1, last_updated_utc=now,
                  state="in_progress", remaining_current_catalog_papers=len(catalog)-n,
                  completed_sequences=ids, next_paper=nxt["title_en"], total_translated_pdf_pages=combined["pages"],
                  combined_pdf=combined, next_source_location=next_location)
    progress.update(shared)
    snapshot.update(shared, deliverables=publication)
    write(root / CAT, catalog)
    write(root / PROGRESS, progress)
    write(root / SNAPSHOT, snapshot)
    write(root / PUBLICATION, publication)
    tex = f"{MT}/translated/{n:04d}"
    state["records"].append(dict(index=n, title_en=current["title_en"], title_zh=title, status="complete",
                                entrypoint=tex+"/main.tex", entrypoint_sha256=sha256(root / tex / "main.tex"),
                                translation_dir=tex, pdf=single["path"], pdf_sha256=single["sha256"],
                                source_dir=source["source_dir"], source_repo_dir=source["source_repo_dir"],
                                source_pdf=source["source_pdf"], source_pdf_sha256=source["source_pdf_sha256"],
                                source_pages=review["upstream_pdf_pages"], translated_pages=single["pages"],
                                qa_dir=f"{MT}/qa/{n:04d}", evidence_scope=f"译文、结构及版面核验见 {report}。"))
    next_item = dict(next_source, planned_translation_dir=f"{MT}/translated/{n+1:04d}",
                     status=PREPARED, catalog_status=PREPARED, translation_started=False,
                     next_source_location=next_location, instruction=f"从{next_location}继续。")
    state.update(completed_count=n, remaining_count=len(catalog)-n, completed_indices=ids,
                 next_index=n+1, next_title=nxt["title_en"], next_source_prepared=True, updated_utc=now,
                 next_item=next_item, combined=dict(pdf=combined["path"], sha256=combined["sha256"],
                                                   pages=combined["pages"]))
    state["catalog"]["sha256"] = sha256(root / CAT)
    state["progress"]["sha256"] = sha256(root / PROGRESS)
    state["evidence_scope"][f"paper_{n:03d}_review"] = report
    preserved = state["preserved_scope"]
    preserved["completed_translation_indices"] = ids
    preserved["prepared_original_indices"] = sorted(set(preserved["prepared_original_indices"]) | {n,n+1})
    preserved["partial_translation_indices"] = [v for v in preserved.get("partial_translation_indices", []) if v != n]
    preserved["all_catalog_manuscripts_downloaded"] = len(preserved["prepared_original_indices"]) == len(catalog)
    write(root / "handoff_state.json", state)
    handoff_text(root, n, title, single, combined, next_source, next_location, now)


def verify(root, *args):
    result = subprocess.run([sys.executable, "-B", "verify_project.py", *args, "--json"], cwd=root,
                            stdout=subprocess.PIPE, text=True)
    report = json.loads(result.stdout)
    if result.returncode or report["result"] not in {"created", "pass"}:
        raise ValueError("Project validation failed: " + json.dumps(report.get("errors", report),
                                                                    ensure_ascii=False)[:4000])


def candidate(repo, wt, upstream, args):
    root = wt / PROJECT
    sys.dont_write_bytecode = True
    verify(root)
    state, catalog = read(root / "handoff_state.json"), read(root / CAT)
    n = args.index
    require(len(catalog) == 721 and state["source_commit"] == PIN and state["next_index"] == n
            and state["completed_indices"] == list(range(1,n)) and state["completed_count"] == n-1,
            "Latest main has a different continuation; read it again")
    require(1 <= n < len(catalog), "Use the final-catalog closure procedure for the last paper")
    original, _ = prepare_original(upstream, root, catalog[n-1])
    following, location = prepare_original(upstream, root, catalog[n])
    review, pdf, report = review_and_copy(repo, root, args, original)
    single = pdf_record(root, pdf)
    previous = read(root / PUBLICATION)["combined"]
    combined = volume(root, previous, pdf, n, args.title)
    update_state(root, args, state, catalog, original, following, location, review, report, single, combined)
    verify(root, "--create-manifest")
    verify(root)
    for command in ("status", "next"):
        subprocess.run([sys.executable, "-B", "resume.py", command, "--json"], cwd=root, check=True)
    require(remote_main(repo) == args.base, "main advanced during validation; rebuild against the latest main")
    git(wt, "add", "--", PROJECT)
    git(wt, "diff", "--cached", "--check", "--", PROJECT+"/handoff_state.json",
        PROJECT+"/"+PROGRESS, PROJECT+"/"+PUBLICATION, PROJECT+"/"+SNAPSHOT)
    git(wt, "commit", "-m", f"完成第{n:03d}篇《{args.title}》中文全译，核验单篇及合订本")
    return git_text(wt, "rev-parse", "HEAD")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--repo", type=Path, default=Path.cwd(), help="existing translation Git checkout")
    parser.add_argument("--upstream-git", type=Path, help="local clone (or bare repository) of openai/math")
    parser.add_argument("--index", required=True, type=int)
    parser.add_argument("--title", required=True, help="reviewed Chinese title used in the PDF filename")
    for kind in ("tex", "pdf", "review"):
        parser.add_argument("--"+kind+"-commit", required=True)
    parser.add_argument("--pdf-path", help="PDF blob path relative to the Git repository at --pdf-commit")
    parser.add_argument("--result-json", type=Path,
                        help="write a machine-readable result after verifying the candidate")
    parser.add_argument("--push-candidate", action="store_true", help="push only the new candidate ref")
    args = parser.parse_args()
    require(args.title.strip() == args.title and len(PurePosixPath(relpath(args.title)).parts) == 1
            and all(ord(c) >= 32 for c in args.title), "Invalid title")
    repo = Path(git_text(args.repo, "rev-parse", "--show-toplevel"))
    args.base = remote_main(repo)
    for rev in (args.base, args.tex_commit, args.pdf_commit, args.review_commit):
        obtain_commit(repo, rev)
    args.review = read_review(repo, args)
    preflight = json.loads(git(repo, "show", args.base+":"+PROJECT+"/handoff_state.json"))
    require(preflight["next_index"] == args.index and preflight["completed_count"] == args.index-1,
            "Requested paper is not the first unpublished manuscript on main")
    with tempfile.TemporaryDirectory(prefix="math-publication-") as tmp:
        temp = Path(tmp)
        upstream = args.upstream_git.resolve() if args.upstream_git else temp / "fixed-upstream.git"
        if args.upstream_git:
            require(git_text(upstream, "rev-parse", PIN + "^{commit}") == PIN, "Missing fixed upstream commit")
        else:
            subprocess.run(["git", "init", "--bare", str(upstream)], check=True)
            git(upstream, "remote", "add", "origin", UPSTREAM)
            git(upstream, "config", "remote.origin.promisor", "true")
            git(upstream, "config", "remote.origin.partialclonefilter", "blob:none")
            git(upstream, "fetch", "--depth=1", "--filter=blob:none", "--no-tags", "origin", PIN)
        wt = temp / "candidate"
        git(repo, "worktree", "add", "--detach", wt, args.base)
        try:
            sha = candidate(repo, wt, upstream, args)
            branch = f"release-candidate/{args.index:03d}-{sha[:12]}"
            ref = "refs/heads/" + branch
            git(repo, "update-ref", ref, sha, "0"*40)
            if args.push_candidate:
                require(remote_main(repo) == args.base, "main advanced before candidate push")
                git(repo, "push", "origin", ref + ":" + ref)
                require(git_text(repo, "ls-remote", "--exit-code", "origin", ref).split()[0] == sha,
                        "Remote candidate readback mismatch")
            result = {"candidate": branch, "commit": sha, "parent_main": args.base,
                      "pushed_candidate": args.push_candidate}
            if args.result_json:
                write(args.result_json.resolve(), result)
            print(json.dumps(result, ensure_ascii=False))
        finally:
            # Only the newly created disposable worktree is removed.
            git(repo, "worktree", "remove", "--force", wt)


if __name__ == "__main__":
    main()
