"""Recreate title links and author ordering of the released integral-means papers."""
from pathlib import Path
import subprocess


def prepare(directory, entry):
    # Do not alter either the upstream source or the installed style.
    # alpha.bst permits modified copies under a different filename.
    path = subprocess.check_output(["kpsewhich", "alpha.bst"], text=True).strip()
    style = Path(path).read_text(encoding="utf-8")
    edits = [
        ("ENTRY\n  { address", "ENTRY\n  { url\n    address"),
        ("{ calc.label\n  sort.label", '{ calc.label\n  ""'),
        ("FUNCTION {format.title}", r'''FUNCTION {title.link}
{ url empty$
    'skip$
    { "\href{" url * "}{" * swap$ * "}" * }
  if$
}

FUNCTION {format.title}'''),
        ('{ title "t" change.case$ }', '{ title "t" change.case$ title.link }'),
        ('{ title emphasize\n}', '{ title emphasize title.link\n}'),
    ]
    for old, new in edits:
        if style.count(old) != 1:
            raise ValueError(f"Unsupported alpha.bst revision at {old}")
        style = style.replace(old, new)
    (directory / "math-title-links.bst").write_bytes(style.encode())
    aux = directory / (entry + ".aux")
    old = br"\bibstyle{alphaurl}"
    if aux.read_bytes().count(old) != 1:
        raise ValueError("Expected one alphaurl bibliography")
    aux.write_bytes(aux.read_bytes().replace(old, br"\bibstyle{math-title-links}"))

