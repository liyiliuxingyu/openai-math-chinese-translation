"""在新目录中还原同一提交的完整 Lean 源码，并放入已核对的中文注释副本。"""
import argparse
from pathlib import Path
import shutil
import subprocess

from verify import MANIFEST, PIN, SOURCE, verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="将新建的目录，不覆盖既有目录")
    parser.add_argument("--upstream", default="https://github.com/openai/math.git",
                        help="上游 Git 地址或本地 Git 仓库绝对路径")
    args = parser.parse_args()
    dest = args.destination.resolve()
    dest.mkdir(parents=False, exist_ok=False)

    def git(*argv):
        subprocess.run(["git", "-C", str(dest), *argv], check=True)

    git("init", "-q")
    git("remote", "add", "origin", args.upstream)
    git("config", "remote.origin.promisor", "true")
    git("config", "remote.origin.partialclonefilter", "blob:none")
    git("fetch", "--depth=1", "--filter=blob:none", "--no-tags", "origin", PIN)
    git("sparse-checkout", "init", "--cone")
    git("sparse-checkout", "set", "lean")
    git("checkout", "--detach", PIN)
    verify(dest)
    for name, item in MANIFEST["files"].items():
        if name.endswith(".lean") and item["counts"].get("translated"):
            shutil.copyfile(SOURCE / name, dest / "lean" / name)
    verify(dest, dest / "lean")
    print("已准备完整的 Lean 源码。尚未下载 Lake 依赖或编译。")
    print(dest / "lean")


if __name__ == "__main__":
    main()
