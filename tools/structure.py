"""Check a parallel LaTeX tree (paper.tex -> main.tex, same relative includes).

Python 3.11+. This checks structure, not translation quality or proof validity.
Supports the math delimiters and inline thebibliography convention used by 0128.
Source and translation must keep the same blank-line paragraph boundaries.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

ENV = re.compile(r"\\(begin|end)\{([^}]+)\}")
LABEL = re.compile(r"\\label\{([^}]+)\}")
REF = re.compile(r"\\(ref|eqref|pageref|autoref|cref|Cref)\*?\{([^}]+)\}")
CITE = re.compile(r"\\(cite\w*)\s*(?:\[([^]]*)\])?\{([^}]+)\}")
INPUT = re.compile(r"\\(?:input|include)\{([^}]+)\}")
BIB = re.compile(r"\\bibitem(?:\[[^]]*\])?\{([^}]+)\}")
TITLE = re.compile(r"(?m)^译名《(.+)》。[ \t]*$")
HAN = re.compile("[\u3400-\u9fff]")
MATH = re.compile(
    r"\\\[.*?\\\]|\\\(.*?\\\)|\$\$.*?\$\$|(?<!\\)\$.*?(?<!\\)\$|"
    r"\\begin\{(equation\*?|align\*?|gather\*?|multline\*?|displaymath)\}.*?\\end\{\1\}", re.S)
COMMAND = re.compile(
    r"\\(?:(?:sub)*section|paragraph|subparagraph|appendix|caption|item|footnote(?:mark|text)?|"
    r"maketitle|nonumber|notag|multicolumn|hline)\b\*?"
    r"|\\(?:input|include|url|href|tag|bibitem|includegraphics|setcounter|addtocounter)"
    r"\*?(?:\[[^]]*\])?\{[^}]*\}")
NOTE = re.compile(r"\\(?:text|hbox)\s*\{")
TIKZ = re.compile(r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}", re.S)
NODE = re.compile(r"(\\node(?:\[[^\]]*\])?\s*at\s*\([^)]*\)\s*)\{(.*?)\};", re.S)
MARKER = r"\begin{document}"


def read(path):
    data = path.read_bytes()
    body = re.sub(r"(?<!\\)%[^\n]*", "", data.decode("utf-8-sig").replace("\r\n", "\n"))
    return body, hashlib.sha256(data).hexdigest()


def tokens(s):
    # Preserve command boundaries: \alpha x and \alphax are distinct.
    return tuple(re.findall(r"\\[a-zA-Z]+|\\.|[^\s]", s))


def math_tokens(s):
    # Strip prose only, retaining embedded variables, numbers and symbols.
    parts = []
    while m := NOTE.search(s):
        parts.append(s[:m.start()])
        start, depth = m.end(), 1
        for j in range(start, len(s)):
            if s[j-1] != "\\":
                depth += int(s[j] == "{") - int(s[j] == "}")
            if depth == 0:
                break
        if depth:
            raise ValueError("unclosed math annotation")
        note = s[start:j]
        for token in re.findall(r"\$[^$]*\$|\\[a-zA-Z]+|[A-Za-z]+|\d+|[+\-<>=_^]", note):
            if token.isalpha() and len(token) > 1:
                continue
            parts.append(" " + token + " ")
        s = s[j+1:]
    parts.append(s)
    return tokens(re.sub(r"\.(?=\s*\\(?:end\{|]))", "", "".join(parts)))


def citations(s):
    for cmd, note, keys in CITE.findall(s):
        loc = tuple(re.findall(r"\d+(?:\.\d+)*|--|(?<![A-Za-z])[IVXLCDM]+(?![A-Za-z])", note))
        yield cmd, loc, tuple(k.strip() for k in keys.split(","))


def features(s):
    maths = [m.group() for m in MATH.finditer(s)]
    if re.search(r"(?<!\\)\$|\\[\[\]()]", MATH.sub("", s)):
        raise ValueError("unpaired math delimiters")
    display = [x for x in maths if x.startswith((r"\[", r"\begin", "$$"))]
    return dict(
        annotated_math=[i for i, x in enumerate(display) if NOTE.search(x)],
        inline=sorted(math_tokens(x) for x in maths if x not in display),
        display=[math_tokens(x) for x in display],
        env=ENV.findall(s), labels=LABEL.findall(s), references=sorted(REF.findall(s)),
        citations=sorted(citations(s)), structural_commands=COMMAND.findall(s),
        inputs=INPUT.findall(s), bibitems=BIB.findall(s),
        nodes=[sorted(math_tokens(m.group()) for m in MATH.finditer(label))
               for _, label in NODE.findall(s)],
        tikz_geometry=[tokens(NODE.sub(r"\1{};", x)) for x in TIKZ.findall(s)],
        table_rows=[(x.count(r"\\"), x.count("&")) for x in re.findall(
            r"\\begin\{tabular\}(.*?)\\end\{tabular\}", s, re.S)],
        footnotes=re.findall(r"\\footnote\b", s),
    )


def preamble(s):
    decl = re.findall(r"^\\(?:newcommand|DeclareMathOperator|numberwithin|theoremstyle|author).*$", s, re.M)
    theorem = re.sub(r"(\\newtheorem\{[^}]*\}(?:\[[^]]*\])?)\{[^}]*\}", r"\1{}", s)
    return [tokens(v) for v in decl + re.findall(r"^\\newtheorem.*$", theorem, re.M)]


def compare(original, translated):
    errors, files, totals = [], {}, Counter()
    labels, keys, refs, cited, included = [], [], set(), set(), set()
    en = {x.relative_to(original).as_posix() for x in original.rglob("*.tex")}
    zh = {x.relative_to(translated).as_posix() for x in translated.rglob("*.tex")}
    if "paper.tex" not in en or (en - {"paper.tex"}) | {"main.tex"} != zh:
        raise ValueError(f"TeX inventory mismatch: {sorted(en ^ zh)}")
    for name in sorted(en):
        target = "main.tex" if name == "paper.tex" else name
        a, ah = read(original / name)
        b, bh = read(translated / target)
        if name == "paper.tex":
            pa, a = a.split(MARKER)
            pb, b = b.split(MARKER)
            when = re.search(r"\\date\{([A-Za-z]+) (\d+), (\d{4})\}", pa)
            if when:
                month, day, year = when.groups()
                months = "January February March April May June July August September October November December".split()
                date = f"{year}年{months.index(month)+1}月{int(day)}日"
                if r"\date{" + date + "}" not in re.sub(r"\s+", "", pb):
                    errors.append([name, "date mismatch"])
            if preamble(pa) != preamble(pb):
                errors.append([name, "author, math macros, theorem or equation numbering"])
            if not re.search(r"\\title\{[^}]*[\u3400-\u9fff]", pb) or not re.search(r"\\date\{[^}]+\}", pb):
                errors.append([name, "Chinese title or date absent"])
        left, right = [re.split(r"\n\s*\n", x.strip()) for x in (a, b)]
        counts = Counter(blocks=len(left))
        if len(left) != len(right):
            errors.append([name, "blank-line blocks", len(left), len(right)])
        for idx, (x, y) in enumerate(zip(left, right), 1):
            if BIB.search(x):
                titles = TITLE.findall(y)
                if len(titles) != 1 or not HAN.search(titles[0]):
                    errors.append([name, idx, "missing Chinese bibliography title"])
                y = TITLE.sub("", y).strip()
                if x.strip() != y:
                    errors.append([name, idx, "original citation altered"])
            elif not HAN.search(y) and x.strip() != y.strip() and re.search(r"[A-Za-z]{4}", x):
                errors.append([name, idx, "missing Chinese prose"])
            elif not HAN.search(y) and re.search(r"\b[a-zA-Z]{3,}\s+[a-zA-Z]{3,}\b", x):
                errors.append([name, idx, "untranslated block"])
            if any(re.search(r"[A-Za-z]{3}", MATH.sub("", label)) and not HAN.search(tr)
                   for (_, label), (_, tr) in zip(NODE.findall(x), NODE.findall(y))):
                errors.append([name, idx, "untranslated TikZ node"])
            if any(not HAN.search(c) for c in re.findall(r"\\caption\{([^\n]*)", y)):
                errors.append([name, idx, "untranslated caption"])
            u, v = features(x), features(y)
            for field, items in u.items():
                counts[field] += len(items)
                if items != v[field]:
                    errors.append([name, idx, field, len(items), len(v[field])])
            labels.extend(v["labels"])
            refs.update(key for _, key in v["references"])
            keys.extend(v["bibitems"])
            cited.update(key for _, _, group in v["citations"] for key in group)
            included.update(k if k.endswith(".tex") else k+".tex" for k in v["inputs"])
        totals.update(counts)
        files[name] = dict(target=target, source_sha256=ah, translation_sha256=bh, counts=counts)
    for what, defined, used in (("labels", labels, refs), ("bibliography", keys, cited)):
        if missing := sorted(used - set(defined)):
            errors.append(["undefined", what, missing])
        if duplicates := sorted(k for k, n in Counter(defined).items() if n > 1):
            errors.append(["duplicate", what, duplicates])
    if mismatch := included ^ (zh - {"main.tex"}):
        errors.append(["input inventory", sorted(mismatch)])
    return dict(ok=not errors, scope="Parallel TeX structure only, not semantic or mathematical verification",
                files=files, counts=totals, errors=errors)


if __name__ == "__main__":
    try:
        report = compare(*map(Path, sys.argv[1:]))
    except (OSError, ValueError, TypeError) as exc:
        report = dict(ok=False, errors=[str(exc)])
    print(json.dumps(report, indent=2))
    sys.exit(0 if report["ok"] else 1)
