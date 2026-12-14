"""第 173 篇校验。在临时目录内依据 Git 对象生成复算脚本缺失的清单。"""
from pathlib import Path
import hashlib
import json
import subprocess
import sys
from tempfile import TemporaryDirectory

import sympy


def run(src, provenance, target):
    if sys.flags.optimize or sympy.__version__ != "1.14.0":
        raise RuntimeError("需要保留断言并使用 SymPy 1.14.0")
    if target.exists():
        raise FileExistsError(target)
    data = json.loads(provenance.read_bytes())
    prefix = data["source_dir"] + "/verification/"
    pins = {f["path"].removeprefix(prefix): f["sha"] for f in data["source_files"]
            if f["path"].startswith(prefix)}
    inputs = sorted(k for k in pins if k.startswith("programs/") and k.endswith(".py"))
    if len(inputs) != 10 or "reproduce.py" not in pins:
        raise ValueError("原稿文件清单变化")
    with TemporaryDirectory() as tmp:
        base = Path(tmp)
        (base / "programs").mkdir()
        hashes = {}
        for name in ["reproduce.py", *inputs]:
            path = src / name
            if path.parent not in (src, src / "programs"):
                raise ValueError(name)
            b = path.read_bytes()
            if hashlib.sha1(b"blob %d\0" % len(b) + b).hexdigest() != pins[name]:
                raise ValueError(name)
            (base / name).write_bytes(b)
            if name in inputs:
                hashes[path.name] = hashlib.sha256(b).hexdigest()
        manifest = dict(origin="locally derived from verified Git objects", source_files=hashes)
        (base / "SOURCE-MANIFEST.json").write_bytes((json.dumps(manifest, indent=2)+"\n").encode())
        subprocess.run([sys.executable, "-I", str(base / "reproduce.py"),
                        "--output", str(target.resolve())], cwd=base, check=True)
    report = json.loads((target / "RUN.json").read_bytes())
    if not (report["passed"] and len(report["steps"]) == 10 and
            all(step["passed"] and not step["returncode"] for step in report["steps"])):
        raise RuntimeError("复算未通过")
    print("核对通过，共十项。未与上游另存的输出作字节比较。")


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    run(here.parents[1] / "original" / "0173" / "verification",
        here / "source_provenance.json", Path(sys.argv[1]))

