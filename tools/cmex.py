"""Restore missing math extension copy/search mappings in a separate PDF.

Only use built-in CMEX10 or a checked Latin Modern extension subset.
The base Unicode values match glyphtounicode-cmex.tex in lm-mathex.enc order.
Font sizes are visual variants of the same character.
"""
from pathlib import Path
import re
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

LM = "LMMathExtension10-Regular"
# These names are the keys of the 7-bit TeX math extension encoding.
# The font's native AFM code numbers alone are NOT the PDF code numbers.
LM_NAMES = """
parenleftbig parenrightbig bracketleftbig bracketrightbig floorleftbig floorrightbig ceilingleftbig ceilingrightbig
braceleftbig bracerightbig angbracketleftbig angbracketrightbig vextendsingle vextenddouble slashbig backslashbig
parenleftBig parenrightBig parenleftbigg parenrightbigg bracketleftbigg bracketrightbigg floorleftbigg floorrightbigg
ceilingleftbigg ceilingrightbigg braceleftbigg bracerightbigg angbracketleftbigg angbracketrightbigg slashbigg backslashbigg
parenleftBigg parenrightBigg bracketleftBigg bracketrightBigg floorleftBigg floorrightBigg ceilingleftBigg ceilingrightBigg
braceleftBigg bracerightBigg angbracketleftBigg angbracketrightBigg slashBigg backslashBigg slashBig backslashBig
parenlefttp parenrighttp bracketlefttp bracketrighttp bracketleftbt bracketrightbt bracketleftex bracketrightex
bracelefttp bracerighttp braceleftbt bracerightbt braceleftmid bracerightmid braceex arrowvertex
parenleftbt parenrightbt parenleftex parenrightex angbracketleftBig angbracketrightBig unionsqtext unionsqdisplay
contintegraltext contintegraldisplay circledottext circledotdisplay circleplustext circleplusdisplay circlemultiplytext circlemultiplydisplay
summationtext producttext integraltext uniontext intersectiontext unionmultitext logicalandtext logicalortext
summationdisplay productdisplay integraldisplay uniondisplay intersectiondisplay unionmultidisplay logicalanddisplay logicalordisplay
coproducttext coproductdisplay hatwide hatwider hatwidest tildewide tildewider tildewidest
bracketleftBig bracketrightBig floorleftBig floorrightBig ceilingleftBig ceilingrightBig braceleftBig bracerightBig
radicalbig radicalBig radicalbigg radicalBigg radicalbt radicalvertex radicaltp arrowvertexdbl
arrowtp arrowbt bracehtipdownleft bracehtipdownright bracehtipupleft bracehtipupright arrowdbltp arrowdblbt
""".split()


def lm_subset(differences, first, last, widths):
    """Check every assigned code and refuse gaps at nonzero widths."""
    if len(LM_NAMES) != 128 or not 0 <= first <= last < 128 or len(widths) != last-first+1:
        raise ValueError("unexpected Latin Modern font range")
    if not differences.startswith("[") or not differences.endswith("]"):
        raise ValueError("invalid Latin Modern Differences")
    used = set()
    code = None
    after_index = False
    for token in differences[1:-1].replace("/", " /").split():
        if re.fullmatch("[0-9]+", token):
            if after_index:
                raise ValueError("empty Latin Modern code range")
            code = int(token)
            after_index = True
            continue
        if (code is None or not first <= code <= last or code in used or
                token != "/" + LM_NAMES[code]):
            raise ValueError(f"unexpected Latin Modern code or glyph {code} {token}")
        after_index = False
        used.add(code)
        code += 1
    if after_index or not used or any(w != 0 and i not in used for i, w in enumerate(widths, first)):
        raise ValueError("incomplete Latin Modern encoding")
    return sorted(used)


def lm_codes(doc, ref):
    def key(name):
        return doc.xref_get_key(ref, name)
    kind, widths = key("Widths")
    if kind == "xref":
        widths = doc.xref_object(int(widths.split()[0]))
    elif kind != "array":
        raise ValueError("Latin Modern widths unavailable")
    if key("Encoding/BaseEncoding") != ("name", "/WinAnsiEncoding"):
        raise ValueError("unexpected Latin Modern base encoding")
    differences = key("Encoding/Differences")
    if differences[0] != "array":
        raise ValueError("Latin Modern code assignments unavailable")
    return lm_subset(differences[1], int(key("FirstChar")[1]), int(key("LastChar")[1]),
                     [float(x) for x in widths.strip()[1:-1].split()])


def stream(codes=None):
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
    if codes is None:
        codes = list(range(128))
    else:
        body = body.replace("CMEX10-UCS", "LMEX10-UCS")
    for start in range(0, len(codes), 64):
        chunk = codes[start:start+64]
        body += f"{len(chunk)} beginbfchar\n"
        body += "".join(f"<{i:02X}> <{VALUES[i]}>\n" for i in chunk)
        body += "endbfchar\n"
    return (body+"endcmap\nCMapName currentdict /CMap defineresource pop\nend\nend\n").encode("ascii")

def repair(source, output):
    if Path(source).resolve() == Path(output).resolve():
        raise ValueError("Choose a separate output path")
    with pdf.open(source) as doc:
        fonts = {f for p in doc for f in p.get_fonts()
                 if f[2] == "Type1" and f[3].split("+")[-1] in ("CMEX10", LM)}
        mapped = set()
        for ref, _, _, name, _, encoding in fonts:
            if doc.xref_get_key(ref, "ToUnicode")[0] != "null":
                continue
            codes = None
            if name.split("+")[-1] == LM:
                codes = lm_codes(doc, ref)
            elif encoding or int(doc.xref_get_key(ref,"LastChar")[1]) >= 128:
                raise ValueError(f"Unrecognized encoding for {name}")
            mapped.add(name.split("+")[-1])
            cmap = doc.get_new_xref()
            doc.update_object(cmap,"<<>>")
            doc.update_stream(cmap,stream(codes))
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
                        font = span["font"].split("+")[-1]
                        is_lm = LM in mapped and font.startswith("LMMathExtension10-")
                        if (font.endswith("CMEX10") or is_lm) and any(ord(x)<32 for x in span["text"]):
                            raise ValueError(f"Control character on page {b.number+1}")
        print(f"Math extension: checked {len(after)} pages, {len(fonts)} font subsets, mapped {sorted(mapped)}")

if __name__ == "__main__":
    repair(*sys.argv[1:])
