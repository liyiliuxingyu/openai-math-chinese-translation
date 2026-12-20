"""按文件名和中文副本 SHA-256 汇总已入库的成功编译记录。此脚本本身不调用 Lean。"""
import argparse
import hashlib
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent


def need(ok, error):
    if not ok:
        raise ValueError(error)


def read(path):
    return json.loads(path.read_bytes())


def summarize(root, include_lists=False):
    manifest = read(root / 'manifest.json')
    current = {path: row['sha256'] for path, row in manifest['files'].items()
               if path.endswith('.lean')}
    need(len(current) == manifest['summary']['lean'], '清单数量不符')
    built = {'regular': set(), 'weekly': set()}
    history = set()
    runs = set()
    for f in sorted((root / 'validation').glob('*.json')):
        data = read(f)
        weekly = f.name.startswith('weekly-')
        need(data['conclusion' if weekly else 'result'] == 'success', f)
        need(re.fullmatch(r'[0-9a-f]{40}', data['commit']), f)
        need(data['run'] not in runs and data['run'].startswith(
            'https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/'), f)
        runs.add(data['run'])
        targets = set()
        if weekly:
            for number in data['batches']:
                batch = read(root / 'batches' / f'{number:04d}.json')
                need(data['toolchain'] == batch['toolchain'] and data['mathlib'] == batch['mathlib'], f)
                targets.update(item['path'] for item in batch['files'])
            declared = {row['path'] for row in data['compiled'] if row['target']}
            need(bool(targets) and declared == targets, f)
        seen = set()
        for row in data['compiled']:
            path, digest = row['path'], row['sha256']
            need(path in current and path not in seen, (f, path))
            seen.add(path)
            if digest != current[path]:
                old = (path, digest)
                if old not in history:
                    need(any((edition / 'lean' / path).is_file() and
                             hashlib.sha256((edition / 'lean' / path).read_bytes()).hexdigest() == digest
                             for edition in (root / 'editions').iterdir()), ('未归档的旧版', path))
                    history.add(old)
                continue
            built['weekly' if weekly else 'regular'].add(path)
        need(bool(seen), f)
    verified = built['regular'] | built['weekly']
    pending = sorted(set(current) - verified)
    result = dict(source=manifest['commit'], copies=len(current), jobs=len(runs),
                  regular=len(built['regular']), weekly=len(built['weekly']),
                  overlapping=len(built['regular'] & built['weekly']),
                  archived_variants=len(history), verified=len(verified), unverified=len(pending))
    if include_lists:
        result.update(verified_paths=sorted(verified), unverified_paths=pending)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--paths', action='store_true', help='列出已验证与未验证的路径')
    print(json.dumps(summarize(ROOT, parser.parse_args().paths), ensure_ascii=False, indent=2))

