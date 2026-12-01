#!/usr/bin/env python3
"""Audit actual BibTeX output against original and appended Chinese titles.

This is a case-sensitive post-BibTeX check. It deliberately retains every
mathematical character and TeX command, normalizing only whitespace. It also
compares whole Chinese title payloads so Roman numerals and proper names are
covered even outside math mode. No input file is modified.
"""
from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CN = re.compile(r"〔中文题名：(.*?)〕", re.S)
MATH = re.compile(r"(?<!\\)\$(.*?)(?<!\\)\$|(?<!\\)\\\((.*?)(?<!\\)\\\)", re.S)


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compact(value: str) -> str:
    return re.sub(r"\s+", "", value)


def maths(value: str) -> list[str]:
    return [compact(a if a else b) for a, b in MATH.findall(value)]


def braces(value: str, start: int) -> tuple[str, int]:
    assert value[start] == "{"
    depth = 0
    for i in range(start, len(value)):
        if i and value[i - 1] == "\\":
            continue
        if value[i] == "{":
            depth += 1
        elif value[i] == "}":
            depth -= 1
            if not depth:
                return value[start + 1:i], i + 1
    raise ValueError("Unbalanced BibTeX field")


def bib_fields(path: Path) -> dict[str, dict[str, str]]:
    text = path.read_text()
    starts = list(re.finditer(r"(?m)^@\w+\s*\{\s*([^,\s]+)\s*,", text))
    result = {}
    for i, match in enumerate(starts):
        chunk = text[match.end():starts[i + 1].start() if i + 1 < len(starts) else len(text)]
        fields = {}
        for field in re.finditer(r"(?m)^\s*(title|booktitle)\s*=\s*", chunk):
            if chunk[field.end()] != "{":
                raise ValueError("Expected braced title field")
            fields[field.group(1)] = braces(chunk, field.end())[0]
        result[match.group(1)] = fields
    return result


def bbl_entries(path: Path) -> dict[str, str]:
    text = path.read_text()
    matches = list(re.finditer(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", text))
    out = {}
    for i, match in enumerate(matches):
        end = matches[i + 1].start() if i + 1 < len(matches) else text.index(r"\end{thebibliography}", match.end())
        if match.group(1) in out:
            raise ValueError("Duplicate bibitem")
        out[match.group(1)] = text[match.end():end]
    return out


def compare_entry(key, number, source, translated, rendered, old, original_bbl):
    title_rows = []
    expected_cn = []
    errors = []
    for field in ("title", "booktitle"):
        if field not in source:
            continue
        original = source[field]
        target = translated[field]
        appended = CN.findall(target)
        if len(appended) != 1:
            errors.append(f"{field}: expected exactly one appended Chinese title")
            continue
        chinese = appended[0]
        expected_cn.append(chinese)
        prefix = target.split("〔中文题名：", 1)[0]
        original_text_preserved = compact(prefix).replace("{", "").replace("}", "") == compact(original).replace("{", "").replace("}", "")
        source_math, chinese_math = maths(original), maths(chinese)
        original_math_preserved = Counter(source_math) == Counter(maths(prefix))
        chinese_math_matches_original = Counter(source_math) == Counter(chinese_math)
        if not all((original_text_preserved, original_math_preserved, chinese_math_matches_original)):
            errors.append(f"{field}: source-to-appended-title integrity mismatch")
        title_rows.append({
            "field": field, "original_title": original, "expected_chinese_title": chinese,
            "original_title_math": source_math, "expected_chinese_title_math": chinese_math,
            "original_title_text_preserved_in_bib": original_text_preserved,
            "original_title_math_preserved_in_bib": original_math_preserved,
            "chinese_title_math_matches_original_multiset": chinese_math_matches_original,
        })
    current_cn = CN.findall(rendered)
    old_cn = CN.findall(old)
    if len(current_cn) != len(title_rows):
        errors.append("Rendered title/booktitle count mismatch")
    before_math_issues, before_case_issues = [], []
    for i, row in enumerate(title_rows):
        cur = current_cn[i] if i < len(current_cn) else ""
        bef = old_cn[i] if i < len(old_cn) else ""
        expect = row["expected_chinese_title"]
        row["rendered_chinese_title"] = cur
        row["rendered_chinese_title_math"] = maths(cur)
        row["rendered_title_exact_case_sensitive_match_ignoring_whitespace"] = compact(cur) == compact(expect)
        row["rendered_math_exact_case_sensitive_match"] = maths(cur) == maths(expect)
        row["before_fix_rendered_chinese_title"] = bef
        row["before_fix_rendered_math"] = maths(bef)
        if compact(cur) != compact(expect):
            errors.append(f"{row['field']}: actual BBL Chinese title differs from intended title")
        if maths(bef) != maths(expect):
            before_math_issues.append({"key": key, "number": number, "field": row["field"], "expected": maths(expect), "before_fix": maths(bef), "after_fix": maths(cur), "fixed": maths(cur) == maths(expect)})
        if compact(bef) != compact(expect):
            before_case_issues.append({"field": row["field"], "expected": expect, "before_fix": bef, "fixed": compact(cur) == compact(expect)})
    stripped_current = CN.sub("", rendered)
    original_math_match = Counter(maths(stripped_current)) == Counter(maths(original_bbl))
    if not original_math_match:
        errors.append("Math outside Chinese-title appendices differs from original rendered BBL")
    return {
        "number": number, "key": key, "covered": True, "result": "pass" if not errors else "failed",
        "title_fields": title_rows,
        "math_outside_chinese_title_appendices_matches_original_bbl": original_math_match,
        "before_fix_title_case_or_text_differences": before_case_issues,
        "before_fix_mathematical_case_differences": before_math_issues,
        "unresolved_issues": errors,
    }


def run(bbl: Path, pdf: Path) -> dict:
    src = ROOT / "qa/0008/source_parts/references/references.bib"
    translated = ROOT / "translated/0008/references/references.bib"
    before = ROOT / "qa/0008/bibliography_before_case_fix.bbl"
    original = ROOT / "qa/0008/bibliography_order_original/original.bbl"
    s, t = bib_fields(src), bib_fields(translated)
    cur, old, orig = bbl_entries(bbl), bbl_entries(before), bbl_entries(original)
    keys_equal = list(cur) == list(old) == list(orig)
    rows = [compare_entry(key, i, s[key], t[key], cur[key], old[key], orig[key]) for i, key in enumerate(cur, 1)]
    prior_math = [x for row in rows for x in row["before_fix_mathematical_case_differences"]]
    failures = [row["key"] for row in rows if row["unresolved_issues"]]
    regression_keys = {x["key"] for x in prior_math}
    required = {"DarmonGranville1995", "GreenTaoZiegler2012", "GreenTaoZiegler2024Erratum", "GuitartMolina2009"}
    baseline_detected = required <= regression_keys
    passed = len(cur) == 74 and keys_equal and not failures and baseline_detected and all(x["fixed"] for x in prior_math)
    return {
        "result": "pass" if passed else "failed", "paper": "0008", "reviewer": "translate_a",
        "audited_at_utc": datetime.now(timezone.utc).isoformat(),
        "bbl_path": str(bbl), "bbl_sha256": sha(bbl), "pdf_path": str(pdf), "pdf_sha256": sha(pdf),
        "source_bib_sha256": sha(src), "translated_bib_sha256": sha(translated),
        "before_fix_bbl_sha256": sha(before), "original_language_bbl_sha256": sha(original),
        "method": [
            "Parse original and translated BibTeX title/booktitle fields using brace depth; read each actual emitted bibitem from the final .bbl.",
            "Require case-sensitive equality of every rendered Chinese title payload against its intended BibTeX value, normalizing whitespace only.",
            "Compare original-title and appended-Chinese-title mathematical fragment multisets; permit translated word order but preserve every mathematical character and TeX command.",
            "Compare rendered mathematical fragments for each Chinese title directly and case-sensitively, preserving fragment order within the translated title.",
            "Remove Chinese appendices and compare all remaining BBL mathematical fragments against the original-language BBL.",
            "Re-run the same checks on the saved pre-fix BBL to demonstrate detection and subsequent correction of F/A/B/C, U/N and K case changes.",
        ],
        "rendered_entries_expected": 74, "rendered_entries_audited": len(rows),
        "all_74_entries_covered": len(rows) == 74,
        "entry_keys_and_order_match_original_and_before_fix": keys_equal,
        "rendered_title_and_booktitle_fields_audited": sum(len(row["title_fields"]) for row in rows),
        "source_bib_entries_not_rendered": sorted(set(s) - set(cur)),
        "known_pre_fix_math_failures_detected": baseline_detected,
        "before_fix_mathematical_differences": prior_math,
        "all_pre_fix_math_differences_corrected": bool(prior_math) and all(x["fixed"] for x in prior_math),
        "entries": rows, "unresolved_issues": failures,
        "scope": "Post-BibTeX transcription and case preservation of all 74 printed references, not independent bibliographic fact-checking or proof validation.",
        "inputs_modified": False,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--bbl", type=Path, default=ROOT / "translated/0008/main.bbl")
    p.add_argument("--pdf", type=Path, default=ROOT / "translated/0008/main.pdf")
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    report = run(args.bbl, args.pdf)
    if args.output:
        args.output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ("result", "rendered_entries_audited", "rendered_title_and_booktitle_fields_audited", "known_pre_fix_math_failures_detected", "before_fix_mathematical_differences", "unresolved_issues")}, ensure_ascii=False, indent=2))
