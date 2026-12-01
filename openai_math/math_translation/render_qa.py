#!/usr/bin/env python3
"""Render complete-page contact sheets and selected full pages for visual review."""
from pathlib import Path
import argparse
import fitz
from PIL import Image, ImageDraw

ROOT = Path(__file__).resolve().parent
PATHS = {"0001": "translated/0001/main.pdf", "0002": "translated/0002/build/main.pdf",
         "0003": "translated/0003/main.pdf", "0004": "translated/0004/paper.pdf",
         "0005": "translated/0005/paper.pdf", "0006": "translated/0006/paper.pdf",
         "0007": "translated/0007/paper.pdf", "0008": "translated/0008/main.pdf",
         "0009": "translated/0009/paper.pdf", "0010": "translated/0010/main.pdf",
         "0011": "translated/0011/main.pdf", "0012": "translated/0012/main.pdf", "0013": "translated/0013/main.pdf",
         "0014": "translated/0014/paper.pdf", "0015": "translated/0015/main.pdf",
         "0016": "translated/0016/main.pdf", "0017": "translated/0017/paper.pdf",
         "0018": "translated/0018/main.pdf"}


def render(key, selected):
    doc = fitz.open(ROOT / PATHS[key])
    out = ROOT / "qa" / key
    out.mkdir(parents=True, exist_ok=True)
    for first in range(0, len(doc), 12):
        sheet = Image.new("RGB", (900, 1700), "#d8d8d8")
        draw = ImageDraw.Draw(sheet)
        for index in range(first, min(first+12, len(doc))):
            pix = doc[index].get_pixmap(matrix=fitz.Matrix(.46, .46), alpha=False)
            page = Image.frombytes("RGB", (pix.width, pix.height), pix.samples)
            local = index-first
            x, y = (local % 3)*300+13, (local // 3)*425+25
            sheet.paste(page, (x, y))
            draw.text((x, y-17), str(index+1), fill="black")
        sheet.save(out / f"contact_{first//12+1}.jpg", quality=92)
    for number in selected:
        doc[number-1].get_pixmap(matrix=fitz.Matrix(1.4,1.4), alpha=False).save(
            out / f"page_{number}.png")
    print({"paper": key, "pages": len(doc), "contacts": (len(doc)+11)//12,
           "selected": selected, "directory": str(out)})


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("paper", choices=tuple(PATHS))
    p.add_argument("pages", type=int, nargs="*")
    args = p.parse_args()
    render(args.paper, args.pages or [1])
