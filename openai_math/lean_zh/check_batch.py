"""只读核对含原件的批次，无须导入外部仓库。需在 lean_zh 目录运行。"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

from verify import BASE, MANIFEST, PIN, compare, digest, require, strip_notice


def verify_batch(record: Path) -> int:
    batch = json.loads(record.read_text(encoding='utf-8'))
    # Batch records keep their actual translation dates and commits.
    # Earlier objects must still match the current manifest byte for byte.
    expected = "0a7d702ba75db81ba09de7600adeefcd637588c1" if 11 <= batch["batch"] <= 31 else PIN
    require(batch["commit"] == expected and MANIFEST["commit"] == PIN, "底本变化")
    results = []
    for item in batch['files']:
        name = item['path']
        require(name not in results and name.endswith('.lean'), name)
        results.append(name)
        row = MANIFEST['files'][name]
        source = BASE / 'original' / name
        target = BASE / 'lean' / name
        require((BASE / 'original') in source.resolve().parents, name)
        require((BASE / 'lean') in target.resolve().parents, name)
        en, zh = source.read_bytes(), target.read_bytes()
        oid = hashlib.sha1(b'blob %d\0' % len(en) + en).hexdigest()
        require(oid == item['blob'] == row['blob'], name)
        require(digest(en) == item['original_sha256'], name)
        require(digest(zh) == item['translated_sha256'] == row['sha256'], name)
        translated = strip_notice(zh.decode(), bool(item['translated']))
        count = compare(en.decode(), translated, name)
        require(count == item['translated'] == row['counts'].get('translated', 0), name)
        require(len(en.decode().splitlines()) == len(translated.splitlines()) == row['lines'] == item['lines'], name)
    require(bool(results), '空批次')
    return len(results)


if __name__ == '__main__':
    total = sum(verify_batch(p) for p in sorted((BASE / 'batches').glob('*.json')))
    require(total > 0, '找不到批次')
    print(f'已与 {total} 份英文原件逐项比对。不包含 Lean 编译。')
