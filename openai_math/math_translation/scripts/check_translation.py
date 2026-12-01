#!/usr/bin/env python3
"""Compare TeX mathematics and structural anchors in a source and a translation.

This is a conservative transcription check, not an assessment of mathematical
correctness or a guarantee that every sentence was translated. Mathematics is
compared as a multiset, so prose may reorder intact inline formulas. Whitespace
and labels within formulas are ignored. Natural-language contents of text
commands are ignored, but any embedded $...$ mathematics is retained.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re

MATH = re.compile(
    r"(?<!\\)\\\((.*?)\\\)|(?<!\\)\\\[(.*?)\\\]|(?<!\\)\$(?!\$)(.*?)(?<!\\)\$|"
    r"\\begin\{(equation\*?|align\*?|gather\*?|multline\*?)\}"
    r"(.*?)\\end\{\4\}", re.S
)
ANCHOR = re.compile(
    r"\\(label|ref|eqref|cref|Cref|cite|citep|citet|bibitem|url|href)"
    r"\s*(?:\[[^\]]*\]\s*)*\{([^{}]*)\}"
)
ENVIRONMENT = re.compile(r"\\(begin|end)\{([^{}]+)\}")

def body(match):
    return next(g for g in
                (match.group(1), match.group(2), match.group(3), match.group(5))
                if g is not None)

def canonical_math(source):
    source = re.sub(r"\\label\{[^}]*\}", "", source)
    pos = 0
    while True:
        match = re.search(r"\\(?:text|textrm|textnormal|hbox|mbox)\{", source[pos:])
        if not match:
            break
        start = pos + match.start()
        inner_start = pos + match.end()
        end = inner_start
        level = 1
        while level and end < len(source):
            if source[end] == "{" and source[end - 1] != "\\":
                level += 1
            if source[end] == "}" and source[end - 1] != "\\":
                level -= 1
            end += 1
        embedded_math = "".join(
            re.findall(r"\$[^$]*\$", source[inner_start:end - 1])
        )
        replacement = embedded_math
        source = source[:start] + replacement + source[end:]
        pos = start + len(replacement)
    return re.sub(r"\s+", "", source)

def differences(first, second):
    def records(counter):
        return [{"value": value, "count": count}
                for value, count in sorted(counter.items())]
    return {"missing_from_translation": records(first - second),
            "added_in_translation": records(second - first)}

def compare(original_path, translated_path):
    original = original_path.read_text(encoding="utf-8")
    translated = translated_path.read_text(encoding="utf-8")
    original_math = Counter(canonical_math(body(m))
                            for m in MATH.finditer(original))
    translated_math = Counter(canonical_math(body(m))
                              for m in MATH.finditer(translated))
    original_anchors = Counter(ANCHOR.findall(original))
    translated_anchors = Counter(ANCHOR.findall(translated))
    original_envs = Counter(ENVIRONMENT.findall(original))
    translated_envs = Counter(ENVIRONMENT.findall(translated))
    return {
        "source_bytes": original_path.stat().st_size,
        "translation_bytes": translated_path.stat().st_size,
        "source_math_fragments": sum(original_math.values()),
        "translation_math_fragments": sum(translated_math.values()),
        "math_equal": original_math == translated_math,
        "anchors_equal": original_anchors == translated_anchors,
        "environment_counts_equal": original_envs == translated_envs,
        "math_differences": differences(original_math, translated_math),
        "anchor_differences": differences(original_anchors, translated_anchors),
        "environment_differences": differences(original_envs, translated_envs)
    }

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path, help="Source TeX directory")
    parser.add_argument("translated", type=Path, help="Translated TeX directory")
    parser.add_argument("--files", nargs="+",
                        help="Relative TeX paths; default: all source .tex files")
    parser.add_argument("--output", type=Path, help="Write complete JSON report")
    parser.add_argument("--brief", action="store_true", help="Print only the overall result")
    args = parser.parse_args()
    files = (list(map(Path, args.files)) if args.files else
             sorted(path.relative_to(args.original)
                    for path in args.original.rglob("*.tex")))
    results = {}
    for relative in files:
        target = args.translated / relative
        results[str(relative)] = (
            compare(args.original / relative, target)
            if target.exists() else {"error": "Translation file missing"}
        )
    all_equal = all(
        result.get("math_equal") and result.get("anchors_equal")
        and result.get("environment_counts_equal")
        for result in results.values()
    )
    report = {
        "method": (
            "Compare formula multisets after ignoring whitespace, labels within "
            "formulas, and natural-language text commands (text, textrm, "
            "textnormal, hbox, mbox); embedded $...$ math is retained. Also "
            "compare label/ref/eqref/cref/"
            "Cref/cite/citep/citet/bibitem/URL anchors and begin/end environment "
            "counts. This does not assess mathematical truth or prose fidelity."
        ),
        "source": str(args.original.resolve()),
        "translation": str(args.translated.resolve()),
        "all_equal": all_equal,
        "files": results
    }
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, ensure_ascii=False, indent=2)
                               + "\n", encoding="utf-8")
    if args.brief:
        print(json.dumps({"all_equal": all_equal, "files": len(results),
                          "differences": [name for name, r in results.items()
                            if not (r.get("math_equal") and r.get("anchors_equal")
                                    and r.get("environment_counts_equal"))]},
                         ensure_ascii=False))
    else:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    raise SystemExit(0 if all_equal else 1)

if __name__ == "__main__":
    main()
