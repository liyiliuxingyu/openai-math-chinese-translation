#!/usr/bin/env python3
"""Build translated manuscripts with XeLaTeX and report actionable diagnostics."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
PAPERS = {
    "0001": ROOT / "translated/0001",
    "0002": ROOT / "translated/0002/build",
    "0003": ROOT / "translated/0003",
    "0004": ROOT / "translated/0004",
    "0005": ROOT / "translated/0005",
    "0006": ROOT / "translated/0006",
    "0007": ROOT / "translated/0007",
    "0008": ROOT / "translated/0008",
    "0009": ROOT / "translated/0009",
    "0010": ROOT / "translated/0010",
    "0011": ROOT / "translated/0011",
    "0012": ROOT / "translated/0012",
    "0013": ROOT / "translated/0013",
    "0014": ROOT / "translated/0014",
    "0015": ROOT / "translated/0015",
    "0016": ROOT / "translated/0016",
    "0017": ROOT / "translated/0017",
    "0018": ROOT / "translated/0018",
}


def build(key):
    directory = PAPERS[key]
    main_tex = "paper.tex" if key in {"0004", "0005", "0006", "0007", "0009", "0014", "0017"} else "main.tex"
    jobname = Path(main_tex).stem
    env = os.environ.copy()
    config = ROOT / "deps/latex_env.json"
    if config.exists():
        env.update(json.loads(config.read_text()))
    passes = [["xelatex", "-interaction=nonstopmode", "-halt-on-error", main_tex]]
    if any((directory / p).exists() for p in ("references.bib", "references/references.bib", "refs.bib")):
        passes.append(["bibtex", jobname])
    passes += [["xelatex", "-interaction=nonstopmode", "-halt-on-error", main_tex]] * 3
    for index, command in enumerate(passes, 1):
        run = subprocess.run(command, cwd=directory, env=env, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (directory / f"build_pass_{index}.txt").write_text(run.stdout)
        print(json.dumps({"paper": key, "pass": index, "tool": command[0],
                          "returncode": run.returncode}, ensure_ascii=False), flush=True)
        if run.returncode:
            print(run.stdout[-7000:], flush=True)
            return False
    log = (directory / (jobname + ".log")).read_text(errors="replace")
    findings = [line for line in log.splitlines() if re.search(
        r"^!|Overfull|Missing character|LaTeX Warning:|Package .* Warning:", line)]
    print(json.dumps({"paper": key, "diagnostics": findings,
                      "pdf": str(directory / (jobname + ".pdf"))}, ensure_ascii=False), flush=True)
    return True


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("papers", nargs="+", choices=tuple(PAPERS))
    args = parser.parse_args()
    raise SystemExit(0 if all(build(key) for key in args.papers) else 1)
