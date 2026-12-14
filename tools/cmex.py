"""Add missing CMEX10 copy/search mappings to a new PDF without changing page appearance.

Use only for the built-in 7-bit CMEX10 encoding. The code order follows
cmex10.afm; the base Unicode values match glyphtounicode-cmex.tex.
Font sizes are visual variants of the same character.
"""
from pathlib import Path
import sys
import pymupdf as pdf

VALUES = """
0028 0029 005B 005D 230A 230B 2308 2309 007B 007D 27E8 27E9 20D3 20E6 002F 005C
0028 0029 0028 0029 005B 005D 230A 230B 2308 2309 007B 007D 27E8 27E9 002F 005C
0028 0029 005B 005D 230A 230B 2308 2309 007B 007D 27E8 27E9 002F 005C 002F 005C
239B 239E 23A1 23A4 23A3 23A6 23A2 23A5 23A7 23AB 23A9 23AD 23A8 23AC 23AA 23D0
239D 23A0 239C 239F 27E8 27E9 2A06 2A06 222E 222E 2A00 2A00 2A01 2A01 2A02 2A02
2211 220F 222B 22C3 22C2 2A04 22C0 22C1 2211 220F 222B 22C3 22C2 2A04 22C0 22C1
2210 2210 02C6 02C6 02C6 02DC 02DC 02DC 005B 005D 230A 230B 2308 2309 007B 007D
221A 221A 221A 221A 23B7 20D3 231C 20E6 2191 2193 23DF 23DF 23DE 23DE 21D1 21D3
""".split()

def stream():
    if len(VALUES) != 128:
        raise ValueError("CMEX10 map length")
    body = """/CIDInit /ProcSet findresource begin
12 dict begin
begincmap
/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def
/CMapName /CMEX10-UCS def
/CMapType 2 def
1 begincodespacerange
<00> <FF>
endcodespacerange
"""
    for start in (0, 64):
        body += "64 beginbfchar\n"
        body += "".join(f"<{i:02X}> <{VALUES[i]}>\n" for i in range(start,start+64))
        body += "endbfchar\n"
    return (body+"endcmap\nCMapName currentdict /CMap defineresource pop\nend\nend\n").encode("ascii")

def repair(source, output):
    if Path(source).resolve() == Path(output).resolve():
        raise ValueError("Choose a separate output path")
    with pdf.open(source) as doc:
        fonts = {f for p in doc for f in p.get_fonts()
                 if f[2] == "Type1" and f[3].split("+")[-1] == "CMEX10"}
        for ref, _, _, name, _, encoding in fonts:
            if doc.xref_get_key(ref, "ToUnicode")[0] != "null":
                continue
            if encoding or int(doc.xref_get_key(ref,"LastChar")[1]) >= 128:
                raise ValueError(f"Unrecognized encoding for {name}")
            cmap = doc.get_new_xref()
            doc.update_object(cmap,"<<>>")
            doc.update_stream(cmap,stream())
            doc.xref_set_key(ref,"ToUnicode",f"{cmap} 0 R")
        doc.save(output, no_new_id=True)
    with pdf.open(source) as before, pdf.open(output) as after:
        if len(before) != len(after) or before.get_toc() != after.get_toc():
            raise ValueError("Page or bookmark change")
        for a,b in zip(before,after):
            if a.get_pixmap().digest != b.get_pixmap().digest or a.get_links() != b.get_links():
                raise ValueError(f"Rendering or link change on page {a.number+1}")
            for block in b.get_text("dict")["blocks"]:
                for line in block.get("lines",[]):
                    for span in line["spans"]:
                        if span["font"].endswith("CMEX10") and any(ord(x)<32 for x in span["text"]):
                            raise ValueError(f"Control character on page {b.number+1}")
        print(f"CMEX10: checked {len(after)} pages, {len(fonts)} font subsets")

if __name__ == "__main__":
    repair(*sys.argv[1:])
