"""Compare each registered single PDF to its own page range in the cumulative PDF."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

import fitz


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def verify(root, count):
    registry = json.loads((root / "math_translation/publication_manifest.json").read_bytes())
    papers, current = registry["papers"], registry["combined"]
    volume = root / current["path"]
    if [p["sequence"] for p in papers] != list(range(1, count + 1)) or digest(volume) != current["sha256"]:
        raise ValueError("Requested paper range or cumulative PDF SHA256 differs from the registry")
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("published_combiner", root / "tools/rebuild_combined.py")
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    offset = internal = external = 0
    expected_toc, checked = [], []
    for paper in papers:
        n, single = paper["sequence"], root / paper["path"]
        if digest(single) != paper["sha256"]:
            raise ValueError(f"Paper {n} digest differs from the registry")
        with fitz.open(single) as src:
            pages = len(src)
            if pages != paper["pages"]:
                raise ValueError(f"Paper {n} has {pages} pages")
            expected_toc.append([1, f"第 {n:03d} 篇　{paper['title_zh']}", offset + 1])
            expected_toc.extend([level + 1, title, page + offset] for level, title, page in src.get_toc())
        paper_internal = paper_external = 0
        for start in range(0, pages, 80):
            with fitz.open(single) as src, fitz.open(volume) as out:
                for page in range(start, min(start + 80, pages)):
                    try:
                        helper.verify_page(src, page, out, offset)
                    except Exception as exc:
                        raise ValueError(f"Paper {n}, page {page + 1}, cumulative page {offset + page + 1}: {exc}") from exc
                    for link in src[page].get_links():
                        if link["kind"] == fitz.LINK_URI:
                            paper_external += 1
                        else:
                            paper_internal += 1
            fitz.TOOLS.store_shrink(100)
        for field, actual in (("internal_links", paper_internal), ("external_links", paper_external)):
            if field in paper and paper[field] != actual:
                raise ValueError(f"Paper {n} {field}: recorded {paper[field]}, observed {actual}")
        checked.append(dict(sequence=n, first_page=offset + 1, last_page=offset + pages,
                            sha256=paper["sha256"], internal_links=paper_internal, external_links=paper_external))
        offset += pages
        internal += paper_internal
        external += paper_external
    with fitz.open(volume) as out:
        toc = out.get_toc()
        if len(out) != offset or offset != current["pages"]:
            raise ValueError("Cumulative page count differs")
        if toc != expected_toc:
            i = next((i for i, (a,b) in enumerate(zip(toc, expected_toc)) if a != b), min(len(toc), len(expected_toc)))
            raise ValueError(f"First differing cumulative bookmark {i}: {toc[i:i+1]} / {expected_toc[i:i+1]}")
    totals = dict(bookmarks=len(expected_toc), internal_links=internal, external_links=external)
    for field, actual in totals.items():
        if current.get(field) != actual:
            raise ValueError(f"Cumulative {field}: recorded {current.get(field)}, observed {actual}")
    return dict(result="pass", completed=count, cumulative_path=current["path"], cumulative_sha256=current["sha256"],
                pages=offset, **totals, engine=f"PyMuPDF {fitz.VersionBind}",
                checks=["PDF hashes", "each page text and dimensions", "link rectangle, target page/coordinates or URI",
                        "complete nested bookmark titles, levels and page destinations"], papers=checked)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root", required=True, type=Path, help="openai_math directory")
    p.add_argument("--count", required=True, type=int)
    p.add_argument("--report", type=Path, help="optional JSON output outside the project")
    a = p.parse_args()
    result = verify(a.root, a.count)
    if a.report:
        a.report.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k:v for k,v in result.items() if k != "papers"}, ensure_ascii=False))
