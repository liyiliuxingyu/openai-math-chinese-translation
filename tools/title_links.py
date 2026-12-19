"""Recreate title links and bibliography order of selected published PDFs."""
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


def prepare_plain(directory, entry):
    """Use the article titles as DOI/arXiv anchors as in the PDF for 0249."""
    path = subprocess.check_output(["kpsewhich", "plain.bst"], text=True).strip()
    style = Path(path).read_text(encoding="utf-8")
    edits = [
        ("ENTRY\n  { address", "ENTRY\n  { doi\n    eprint\n    address"),
        ("FUNCTION {format.title}", r'''FUNCTION {title.link}
{ doi empty$
    { eprint empty$
        'skip$
        { "\href{http://arxiv.org/abs/" eprint * "}{" * swap$ * "}" * }
      if$
    }
    { "\href{http://dx.doi.org/" doi * "}{" * swap$ * "}" * }
  if$
}

FUNCTION {format.title}'''),
        ('{ title "t" change.case$ }', '{ title "t" change.case$ title.link }'),
        ('{ title emphasize\n}', '{ title emphasize title.link\n}'),
    ]
    for old, new in edits:
        if style.count(old) != 1:
            raise ValueError(f"Unsupported plain.bst revision at {old}")
        style = style.replace(old, new)
    (directory / "math-plain-links.bst").write_bytes(style.encode())
    aux = directory / (entry + ".aux")
    old = br"\bibstyle{plainurl}"
    if aux.read_bytes().count(old) != 1:
        raise ValueError("Expected one plainurl bibliography")
    aux.write_bytes(aux.read_bytes().replace(old, br"\bibstyle{math-plain-links}"))
