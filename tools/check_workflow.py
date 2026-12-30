"""Check the pinned Actions in translation.yml against the maintenance table."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]


def check(workflow, maintenance):
    pins = {}
    for name, tag, repo, release, sha in re.findall(
        r'\|\s*\[actions/([\w-]+) (v[\d.]+)\]\(https://github\.com/actions/'
        r'([\w-]+)/releases/tag/(v[\d.]+)\)\s*\|\s*`([a-f0-9]{40})`\s*\|',
        maintenance,
    ):
        if (repo, release) != (name, tag) or name in pins:
            raise ValueError(f'Action release reference: {name}')
        pins[name] = (sha, tag)
    if set(pins) != {'checkout', 'upload-artifact', 'download-artifact', 'setup-python'}:
        raise ValueError('Check action versions in MAINTENANCE.md')
    seen = set()
    for n, line in enumerate(workflow.splitlines(), 1):
        if not re.match(r'^\s*(?:-\s+)?uses\s*:', line):
            continue
        match = re.fullmatch(r'\s*(?:-\s+)?uses:\s*actions/([\w-]+)@([a-f0-9]{40})\s+# (v[\d.]+)', line)
        if not match or pins.get(match[1]) != match.groups()[1:]:
            raise ValueError(f'translation.yml:{n}: check pinned action and version')
        seen.add(match[1])
    if seen != set(pins):
        raise ValueError('Workflow and documented actions differ')


if __name__ == '__main__':
    check((root / '.github/workflows/translation.yml').read_text(encoding='utf-8'),
          (root / 'MAINTENANCE.md').read_text(encoding='utf-8'))
    print('Verified action pins and release references')
