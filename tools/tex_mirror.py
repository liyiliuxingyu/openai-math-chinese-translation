"""Make a temporary copy of APT sources for the TeX download retry."""
import re
import sys
from pathlib import Path


# Hosted Ubuntu runners may point at a mirror list which selects Azure again.
MIRROR = re.compile(
    rb"(?<!\S)(?:https?://azure\.archive\.ubuntu\.com/ubuntu"
    rb"|mirror\+file:/+etc/apt/apt-mirrors\.txt)/?(?=\s|$)"
)


def copy_sources(apt: Path, output: Path) -> int:
    parts = output / "sources.list.d"
    parts.mkdir()
    legacy = apt / "sources.list"
    sources = sorted(
        path for path in (apt / parts.name).glob("*")
        if path.suffix in {".list", ".sources"} and path.is_file()
    )
    changed = 0
    for path in [legacy, *sources]:
        dest = output / path.name if path == legacy else parts / path.name
        data = path.read_bytes() if path.is_file() else b""
        updated, count = MIRROR.subn(b"https://archive.ubuntu.com/ubuntu", data)
        with dest.open("xb") as f:
            f.write(updated)
        changed += count
    return changed


if __name__ == "__main__":
    replacements = copy_sources(Path("/etc/apt"), Path(sys.argv[1]))
    print(f"Ubuntu archive URLs substituted for TeX retry: {replacements}")

