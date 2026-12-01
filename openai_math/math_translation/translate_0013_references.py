#!/usr/bin/env python3
"""Add Chinese titles and translate prose notes while preserving source metadata."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
QA = ROOT / 'qa/0013'
SOURCE = QA / 'source_parts/refs.bib'
TARGET = ROOT / 'translated/0013/refs.bib'
TITLES = {
    'MRT15': 'Chowla 猜想的一种平均形式',
    'MR16': '短区间中的积性函数',
    'Tao16': '二点相关的对数平均 Chowla 猜想与 Elliott 猜想',
    'TT19': '几乎所有尺度上积性函数相关的结构及其对 Chowla 猜想和 Elliott 猜想的应用',
    'TT26': '定量相关与连续整数素因子的若干问题',
    'HR21': '扩张、整除性与奇偶性',
    'Pilatte26': '二点对数 Chowla 猜想的改进界',
    'Braverman10': r'对数幂级独立性能骗过 $AC^0$ 电路',
    'Koukoulopoulos19': '素数的分布',
    'Chowla65': 'Riemann 猜想与 Hilbert 第十问题',
    'Elliott92': '论积性函数的相关',
    'Halasz71': '论加性算术函数的分布与积性算术函数的平均值',
    'GS07': r'大的特征标和：拟似特征标与 P{\'o}lya--Vinogradov 定理',
    'GHS19': r'Hal{\'a}sz 定理的一个新证明及其推论',
    'AGM03': r'近似 $k$ 重独立性与 $k$ 重独立性',
    'Bazzi09': '对数幂级独立性能骗过 DNF 公式',
    'Razborov08': 'Bazzi 定理的一个简单证明',
    'LinialNisan90': '近似容斥',
    'Rota1964': r'论组合理论的基础。第一部分：M\"obius 函数理论',
    'ErdosSzekeres1935': '几何中的一个组合问题',
    'KMT23': '论 Elliott 猜想及其应用',
}
BOOKTITLES = {}
NOTES = {
    'MRT15': '修正版：arXiv:1503.05121v3，2022 年 3 月 1 日',
    'TT26': 'arXiv:2512.01739v2，2026 年 4 月 25 日；初版于 2025 年发布',
    'HR21': 'arXiv:2103.06853v2，2021 年 4 月 13 日',
    'Pilatte26': '2026 年 9 月 10 日在线发表；引用版本为 arXiv:2310.19357v3，2026 年 8 月 25 日；初版于 2023 年发布',
    'Braverman10': r'六页\href{https://www.cs.toronto.edu/~mbraverm/Papers/FoolAC0v7.pdf}{作者版本}中的推论 2',
    'AGM03': '作者版本日期为 2003 年 12 月 12 日；定理 2.1 及第 3.1 节',
    'Razborov08': 'Electronic Colloquium on Computational Complexity，报告 TR08-081，2008 年 9 月 11 日',
    'KMT23': 'arXiv:2304.05344v2，2023 年 5 月 26 日',
}


def entries(text):
    matches = list(re.finditer(r'(?m)^@\w+\{([^,]+),', text))
    return [(m.group(1), m.start(), matches[i + 1].start() if i + 1 < len(matches) else len(text))
            for i, m in enumerate(matches)]


def span(text, field):
    m = re.search(r'(?m)^\s*' + field + r'\s*=\s*\{', text)
    if not m:
        return None
    start = m.end()
    depth = 1
    for i in range(start, len(text)):
        if i and text[i - 1] == '\\':
            continue
        if text[i] == '{':
            depth += 1
        elif text[i] == '}':
            depth -= 1
            if depth == 0:
                return start, i
    raise ValueError('Unbalanced field: ' + field)


def math_fragments(text):
    return Counter(re.sub(r'\s+', '', m) for m in re.findall(r'(?<!\\)\$(.*?)(?<!\\)\$', text, re.S))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')


def main():
    source = SOURCE.read_text()
    assert set(TITLES) == {key for key, _, _ in entries(source)}
    parts, audit = [], []
    found_notes, found_books = set(), set()
    for key, first, last in entries(source):
        body = source[first:last]
        changes = []
        for field, translations in [('title', TITLES), ('booktitle', BOOKTITLES)]:
            bounds = span(body, field)
            if bounds is None:
                assert key not in translations, (key, field)
                continue
            start, end = bounds
            old = body[start:end]
            chinese = translations[key]
            assert math_fragments(old) == math_fragments(chinese), (key, field)
            # Put this long bilingual title on two lines; keep style punctuation.
            prefix = r'\newline{}' if key == 'Razborov08' and field == 'title' else ''
            new = old + prefix + '{〔中文题名：' + chinese + '〕}'
            changes.append((start, end, new))
            audit.append({'key': key, 'field': field, 'original': old, 'chinese': chinese, 'translated': new})
            if field == 'booktitle':
                found_books.add(key)
        bounds = span(body, 'note')
        if bounds:
            start, end = bounds
            old, new = body[start:end], NOTES[key]
            changes.append((start, end, new))
            audit.append({'key': key, 'field': 'note', 'original': old, 'chinese': new, 'translated': new})
            found_notes.add(key)
        for start, end, new in sorted(changes, reverse=True):
            body = body[:start] + new + body[end:]
        parts.append(body)
    assert found_notes == set(NOTES) and found_books == set(BOOKTITLES)
    header = (QA / 'translation_header.txt').read_text()
    translated = header + '\n' + ''.join(parts)
    TARGET.write_text(translated)
    urls = lambda s: re.findall(r'https?://[^\s{}]+', s)
    assert urls(source) == urls(translated[len(header):])
    src_entries = {k: source[a:b] for k, a, b in entries(source)}
    dst_entries = {k: translated[a:b] for k, a, b in entries(translated)}
    assert list(src_entries) == list(dst_entries)
    for key, body in dst_entries.items():
        changes = []
        for row in audit:
            if row['key'] != key:
                continue
            start, end = span(body, row['field'])
            assert body[start:end] == row['translated']
            changes.append((start, end, row['original']))
        for start, end, old in sorted(changes, reverse=True):
            body = body[:start] + old + body[end:]
        assert body == src_entries[key], key
    report = {'reference_entries': 21, 'bilingual_booktitles': 0,
              'original_titles_preserved': True, 'all_urls_in_original_order_preserved': True,
              'chinese_titles_case_protected': True, 'source_sha256': sha(SOURCE),
              'translated_sha256': sha(TARGET), 'field_changes': audit}
    write(QA / 'reference_translation_audit.json', report)
    write(QA / 'bibliography_field_check.json', {
        'result': 'pass', 'database_entries': 21, 'title_fields': 21,
        'all_original_metadata_exactly_reconstructed_after_reversing_documented_translations': True,
        'all_bilingual_title_fields_preserve_source_math': True,
        'source_sha256': sha(SOURCE), 'translation_sha256': sha(TARGET)})
    print(json.dumps({'translated_titles': 21, 'bilingual_booktitles': 0,
                      'changed_fields': len(audit), 'bytes': TARGET.stat().st_size}, ensure_ascii=False))


if __name__ == '__main__':
    main()
