#!/usr/bin/env python3
"""Add Chinese titles and translate prose notes while preserving source metadata."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
QA = ROOT / 'qa/0012'
SOURCE = QA / 'source_parts/references.bib'
TARGET = ROOT / 'translated/0012/references.bib'
TITLES = {
    'Goldfeld1979': '二次数域上的椭圆曲线的若干猜想',
    'Hanners2026': 'Birch 与 Swinnerton-Dyer 猜想的解决',
    'KoymansSmith2026': 'Tamagawa 比与无界的 Selmer 矩',
    'Smith2025': 'Birch 与 Swinnerton-Dyer 猜想蕴含 Goldfeld 猜想',
    'OpenAIAnalyticDensityV2': r'Goldfeld 的解析密度猜想与椭圆曲线的 $2$-逆命题',
    'BreuilConradDiamondTaylor2001': r'论 $\mathbb{Q}$ 上椭圆曲线的模性：野性 $3$ 进练习',
    'Li2022': r'模 $L$ 函数二次扭曲的矩',
    'HeathBrown1995': '实特征标和的一个均值估计',
    'HeathBrown2003': '椭圆曲线的平均解析秩',
    'Soundararajan2000': r'二次 Dirichlet $L$ 函数在 $s=\frac{1}{2}$ 处的非消失性',
    'RadziwillSoundararajan2015': r'椭圆曲线二次扭曲的中心 $L$ 值的矩与分布',
    'KowalskiMichelVanderKam2000': r'自守 $L$ 函数在临界带中心的高阶导数的非消失性',
    'PerelliPomykala1997': r'扭曲椭圆 $L$ 函数的平均值',
    'Pomykala1997': r'扭曲椭圆 $L$ 函数在临界点的 $n$ 阶导数的非消失性',
    'SoundararajanYoung2010': r'模 $L$ 函数二次扭曲的二阶矩',
    'Silverman2009': '椭圆曲线的算术',
    'DokchitserAnni2014': r'$\ell$ 进表示及其相关不变量',
    'Erdos1932': 'Chebyshev 的一个定理的证明',
    'Fiorilli2016': '椭圆曲线平均秩的有条件确定',
    'MillerWong2012': '椭圆曲线秩的矩',
    'WeiZhai2026': r'论椭圆曲线 $L$ 函数的 Taylor 展开系数',
}
BOOKTITLES = {'Goldfeld1979': '数论：1979 年卡本代尔会议'}
NOTES = {
    'Goldfeld1979': r'猜想~(B)，第~113 页',
    'Hanners2026': '作者于 2026 年 4 月 5 日上传；概念 DOI；定理 28.1、39.4 和 39.5；第 39.1--39.2 节',
    'KoymansSmith2026': '第 1 版，2026 年 6 月 30 日；定理 1.4',
    'Smith2025': '第 1 版；定理 1.1 和推论 1.2',
    'OpenAIAnalyticDensityV2': r'定理~1.2',
    'Li2022': '预印本中的定位信息依照 arXiv:2208.07343v2',
    'HeathBrown2003': r'2003 年 5 月 7 日预印本中的定理~3，arXiv:math/0305114v1',
    'SoundararajanYoung2010': '预印本中的定位信息依照 arXiv:0907.4747v1',
    'DokchitserAnni2014': 'V. Dokchitser 授课，S. Anni 整理笔记',
    'Fiorilli2016': '预印本中的定位信息依照 arXiv:1403.7108v1',
    'WeiZhai2026': '第 1 版',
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
            new = old + '{〔中文题名：' + chinese + '〕}'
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
        bounds = span(body, 'howpublished')
        if bounds:
            start, end = bounds
            old = body[start:end]
            if key == 'Hanners2026':
                new = '作者上传的稿件'
            elif key == 'OpenAIAnalyticDensityV2':
                new = old.replace('Math Release preprint', 'Math Release 预印本')
                m = re.search(r'\{(OAI:[^{}]+)\}', new)
                assert m
                new = new[:m.start()] + '{\\nolinkurl{' + m.group(1) + '}}' + new[m.end():]
            else:
                raise AssertionError(key)
            changes.append((start, end, new))
            audit.append({'key': key, 'field': 'howpublished', 'original': old, 'chinese': new, 'translated': new})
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
    report = {'reference_entries': 21, 'bilingual_booktitles': 1,
              'original_titles_preserved': True, 'all_urls_in_original_order_preserved': True,
              'chinese_titles_case_protected': True, 'source_sha256': sha(SOURCE),
              'translated_sha256': sha(TARGET), 'field_changes': audit}
    write(QA / 'reference_translation_audit.json', report)
    write(QA / 'bibliography_field_check.json', {
        'result': 'pass', 'database_entries': 21, 'title_fields': 22,
        'all_original_metadata_exactly_reconstructed_after_reversing_documented_translations': True,
        'all_bilingual_title_fields_preserve_source_math': True,
        'source_sha256': sha(SOURCE), 'translation_sha256': sha(TARGET)})
    print(json.dumps({'translated_titles': 21, 'bilingual_booktitles': 1,
                      'changed_fields': len(audit), 'bytes': TARGET.stat().st_size}, ensure_ascii=False))


if __name__ == '__main__':
    main()
