"""按此版本的 Lean 源码识别注释，保留分隔符和注释外的全部字符。"""
import re

CHAR = re.compile(r"'(?:\\(?:x[\da-fA-F]{2}|u[\da-fA-F]{4}|.)|[^\\'\n])'")


START = re.compile(r"""--|/-|["'«]|(?<![\w'])r\#+(?=")""")


def scan(src):
    """依次返回注释内容的起止位置（右端开）和起始标记。支持嵌套块注释。"""
    i = 0
    while (match := START.search(src, i)) is not None:
        i = match.start()
        if src[i] == "r":
            hashes = match[0][1:]
            stop = src.find('"' + hashes, match.end() + 1)
            if stop == -1:
                raise ValueError("原始字符串未闭合")
            i = stop + len(hashes) + 1
            continue
        if src[i] == '"':
            i += 1
            while i < len(src):
                if src[i] == "\\":
                    i += 2
                    continue
                if src[i] == '"':
                    i += 1
                    break
                i += 1
            else:
                raise ValueError("字符串未闭合")
            continue
        if src[i] == "«":
            i = src.index("»", i + 1) + 1
            continue
        if src[i] == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
            char = CHAR.match(src, i)
            if char:
                i = char.end()
                continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            if j < 0:
                j = len(src)
            yield i + 2, j, "--"
            i = j
            continue
        if src.startswith("/-", i):
            j, depth = i + 2, 1
            while j < len(src) and depth:
                if src.startswith("/-", j):
                    depth += 1
                    j += 2
                elif src.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            if depth:
                raise ValueError(f"第 {i} 个字符处的块注释未闭合")
            is_doc = src.startswith(("/--", "/-!"), i) and j - i > 4
            prefix = src[i:i + 3] if is_doc else "/-"
            yield i + len(prefix), j - 2, prefix
            i = j
            continue
        i += 1


def mask(src):
    """只移除注释内容，保留原有换行、注释分隔符及所有其他文本。"""
    out, start = [], 0
    for a, b, _ in scan(src):
        out.append(src[start:a])
        out.append("\n" * src[a:b].count("\n"))
        start = b
    out.append(src[start:])
    return "".join(out)
