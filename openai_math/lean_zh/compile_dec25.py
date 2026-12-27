"""在固定 mathlib 的 lake env 环境编译 12 月 25 日首批只需 mathlib 的模块。"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import re
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parent


def check(test, msg):
    if not test:
        raise ValueError(msg)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compile_edition(root, output):
    base = root / 'lean'
    rev = json.loads((root / 'upstream-2026-12-27.json').read_bytes())
    manifest = json.loads((root / 'manifest.json').read_bytes())
    toolchain = (base / 'lean-toolchain').read_text().strip()
    check(toolchain == Path('lean-toolchain').read_text().strip(), '工具链不符')
    lib = json.loads((base / 'lake-manifest.json').read_bytes())['packages']
    pin, = [dep['rev'] for dep in lib if dep['name'] == 'mathlib']
    cmd = ['git', 'rev-parse', 'HEAD']
    check(subprocess.check_output(cmd).decode().strip() == pin, 'mathlib 版本不符')
    version = subprocess.check_output(['lean', '--version']).decode().strip()
    check('version ' + toolchain.split(':v')[1] + ',' in version, 'Lean 版本不符')
    check(rev['to_commit'] == manifest['commit'], '本次换版底本不符')
    tasks = rev['added_algebra'] + [p for p in rev['added_entries']
                                    if p['path'].startswith('ComparatorChallenges/')]
    check((len(tasks), len({v['path'] for v in tasks})) == (16, 16), '数量')
    deferred = [v for v in tasks if v['path'].endswith('MvPolynomial/Irreducibility.lean')]
    check(len(deferred) == 1, '依赖顺序')
    output.mkdir(exist_ok=False, parents=True)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(output) + os.pathsep + env['LEAN_PATH']

    def build(record):
        name = record['path']
        target = (base / name).resolve()
        check(target.is_relative_to(base) and name.endswith('.lean'), name)
        check(sha(target) == record['translated_sha256'] ==
              manifest['files'][name]['sha256'], name)
        imports = re.findall(r"(?m)^(?:public )?import (?:all )?([\w.']+)", target.read_text(encoding='utf8'))
        check(all(i.startswith('Mathlib.') or i in ('Mathlib', 'OAI.Algebra.MvPolynomial.DegreeSubstitution')
                  for i in imports), name)
        dest = (output / name).with_suffix('.olean')
        dest.parent.mkdir(exist_ok=True, parents=True)
        proc = subprocess.run(['lean', '-DautoImplicit=false', '-j2', '-R', str(base), '-o',
                               str(dest), str(target)], env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        dest.with_suffix('.log').write_bytes(proc.stdout)
        result = dict(path=name, sha256=sha(target), exit_code=proc.returncode,
                      sorry_warnings=len(re.findall(rb"warning: declaration uses [\x60']sorry[\x60']", proc.stdout)))
        print(name, result['exit_code'], result['sorry_warnings'], flush=True)
        check(proc.returncode != 0 or dest.is_file(), name)
        return result

    with ThreadPoolExecutor(max_workers=3) as pool:
        rows = list(pool.map(build, [v for v in tasks if v not in deferred]))
    rows.append(build(deferred[0]))
    data = dict(source=manifest['commit'], toolchain=toolchain, lean=version,
                mathlib=pin, comparator_run=False, full_project_built=False,
                modules=sorted(rows, key=lambda v: v['path']))
    (output / 'results.json').write_bytes((json.dumps(data, ensure_ascii=False, indent=2) + '\n').encode())
    check(all(row['exit_code'] == 0 for row in rows), '部分模块未编译成功，详见输出目录')


if __name__ == '__main__':
    compile_edition(ROOT, Path(sys.argv[1]).resolve())
