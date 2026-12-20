"""从已刊篇号确定合订本范围。目录编号不因未译稿而移动。"""
BASE = 112


def numbering(plan):
    rows = [p["index"] for p in plan["papers"]]
    deferred = plan.get("deferred_indices", [])
    total, nxt = plan["current_total"], plan["next_index"]
    if type(nxt) is not int or not BASE < nxt <= total + 1:
        raise ValueError("下一篇编号超出目录")
    for seq in (rows, deferred):
        if (not isinstance(seq, list)
                or any(type(i) is not int or not BASE < i <= total for i in seq)
                or sorted(set(seq)) != seq):
            raise ValueError("篇号须严格递增且在续译目录内")
    omitted = set(deferred)
    if nxt in omitted or rows != [i for i in range(BASE + 1, nxt) if i not in omitted]:
        raise ValueError("已刊、暂未译与接续篇号不相符")
    ids = list(range(1, BASE + 1)) + rows
    if len(ids) != plan["completed_count"] or len(ids) + plan["current_remaining"] != total:
        raise ValueError("误将篇号当作完成篇数或剩余数不符")
    return ids


def ranges(ids, join="、", dash="–"):
    spans = []
    for i in ids:
        if spans and i == spans[-1][1] + 1:
            spans[-1][1] = i
        elif not spans or i > spans[-1][1]:
            spans.append([i, i])
        else:
            raise ValueError("未按篇号排序或出现重复")
    return join.join(f"{a:03d}" if a == b else f"{a:03d}{dash}{b:03d}" for a, b in spans)


def stem(ids):
    return "OpenAI-math-" + ranges(ids, "_", "-") + "-zh"


def title(ids):
    label = ranges(ids)
    if ids[0] == 1 and ids[-1] == len(ids):
        return f"OpenAI math 中文全译 · 第 001 至 {ids[-1]:03d} 篇"
    return f"OpenAI math 中文全译 · 第 {label} 篇（共 {len(ids)} 篇）"


def check_rows(plan, report):
    numbering(plan)
    for item, row in zip(report["appended"], plan["papers"], strict=True):
        if (item["sha256"] != row["pdf_sha256"] or item["title"] != row["bookmark"]
                or any(item[k] != row[k] for k in ("index", "first", "last"))):
            raise ValueError(f"合订本条目与进度不符，篇号 {row['index']}")

