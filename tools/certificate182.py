"""Check the source bindings and the four lists of coarse endpoints in paper 182."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1] / "paper_updates" / "original" / "0182"
CHECK = ROOT / "verification"
RECORD = CHECK / "data" / "certificate-record.txt"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def bindings():
    text = RECORD.read_text(encoding="utf8")
    pins = {}
    for rel, expected in re.findall(r"\x60((?:build|computation)/[^\x60]+)\x60 \| \x60([a-f0-9]{64})\x60", text):
        path = ROOT / rel.replace("computation/", "verification/")
        if digest(path) != expected:
            raise ValueError(rel)
        pins[path.name] = expected
    if len(pins) != 8:
        raise ValueError("Expected four formula sources and four program sources")
    labels = {}
    for block in text.split("\nLabel: ")[1:]:
        name = block.split(chr(96))[1]
        pairs = re.findall(r"\| \x60\((-?\d+), (-?\d+)\)\x60 \|", block)
        labels[name] = [(int(a), int(b)) for a, b in pairs]
    if list(map(len, labels.values())) != [7, 5, 6, 4]:
        raise ValueError("Unexpected saved pair counts")
    return {k: v for k, v in pins.items() if not k.endswith(".tex")}, labels


def compare(lines, labels):
    # The outer timer is destroyed after the success marker is printed.
    if (len(lines) < 2 or lines.count("OK") != 1 or lines[-2] != "OK"
            or not re.fullmatch(r"TIMING full certificate \d+(?:\.\d+)?(?:[eE][+-]?\d+)? seconds", lines[-1])):
        raise ValueError("Expected one OK followed by full-certificate timing")
    for name, expected in labels.items():
        if lines.count(name) != 1:
            raise ValueError(name)
        actual = ast.literal_eval(lines[lines.index(name) + 1])
        if actual != expected:
            raise ValueError(f"Different endpoint list for {name}")


def run(output):
    sources, labels = bindings()
    print("8 source bindings, 4 groups, 22 saved pairs", flush=True)
    if output is None:
        return
    output = output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    subprocess.run([sys.executable, "-I", "-B", "run-certificate.py", "--output-dir",
                    str(output)], cwd=CHECK, check=True)
    receipt = json.loads((output / "run-receipt.json").read_bytes())
    for key in ("compile_exit_status", "exit_status", "wrapper_exit_status"):
        if receipt[key] != 0:
            raise ValueError(key)
    if not (receipt["terminal_OK"] and receipt["stage_validation"]["passed"]
            and receipt["sources_unchanged"]
            and receipt["source_sha256_before"] == receipt["source_sha256_after"] == sources):
        raise ValueError("Stage or input check failed")
    log = output / "run.log"
    if digest(log) != receipt["log_sha256"]:
        raise ValueError("Log digest mismatch")
    lines = log.read_text(encoding="utf8").splitlines()
    print("\n".join(lines))
    compare(lines, labels)
    print("All six stages and all 22 pairs match. Analytic arguments not tested.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--run", type=Path, help="fresh output directory for the full C++ run")
    run(parser.parse_args().run)

