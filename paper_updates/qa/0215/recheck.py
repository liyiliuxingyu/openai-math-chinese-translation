"""Check the original input manifests and both printed copies of the exact barrier."""
from decimal import Decimal
import hashlib
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[2]
paper = root / "original/0215"
cert = paper / "verification/certificate"
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
for folder, name, expected in [(cert, "package-manifest.json", 22),
                               (paper, "verification/BUILD-INPUTS.json", 57)]:
    rows = json.loads((folder / name).read_bytes())["files"]
    files = {p.relative_to(folder).as_posix() for p in folder.rglob("*")
             if p.is_file() and p != folder / name and
             not (folder == paper and (p == paper / "build/main.bbl" or
                                        (p.parent == paper and p.suffix == ".pdf")))}
    assert len(rows) == len(files) == expected
    assert {r["path"] for r in rows} == files
    for row in rows:
        b = (folder / row["path"]).read_bytes()
        assert len(b) == row["bytes"] and hashlib.sha256(b).hexdigest() == row["sha256"], row
    print(name, expected, "files OK")

inputs = cert / "inputs"
indices = [(i, j) for i in range(23) for j in range(i + 1)
           if i + j <= 22 and (i - j) % 3 == 0]
values = [Decimal(x) for x in (inputs / "newc22").read_text().split()]
assert len(indices) == len(values) == 52
hashes = [hashlib.sha256((inputs / name).read_bytes()).hexdigest()
          for name in ("qP420_gmp", "qP780_gmp", "newc22")]
for path in (paper / "build/tex", root / "translated/0215/tex"):
    rows = re.findall(r"^(\d+) & (\d+) & \$(-?\d+\.\d+)\\times10\^\{(-?\d+)\}\$ \\\\$",
                      (path / "barrier-coefficients.tex").read_text("utf8"), re.M)
    assert [(int(i), int(j)) for i, j, _, _ in rows] == indices
    assert [Decimal(m + "E" + e) for _, _, m, e in rows] == values
    assert re.findall(r"[a-f0-9]{64}", (path / "reproducibility.tex").read_text("utf8")) == hashes
    print(path.relative_to(root).as_posix(), "52 exact coefficients and 3 SHA-256 values OK")
