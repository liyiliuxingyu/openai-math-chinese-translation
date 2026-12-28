"""从已刊篇号确定合订本范围。目录编号不因未译稿而移动。"""
BASE = 112


def schedule(plan):
    """按登记顺序把新稿移到指定断点之前，保留原编号以及原断点后的队列。"""
    total = plan["current_total"]
    deferred = plan.get("deferred_indices", [])
    priorities = plan.get("priority_batches", [])
    if (type(total) is not int or total < BASE or not isinstance(deferred, list)
            or any(type(i) is not int or not BASE < i <= total for i in deferred)
            or sorted(set(deferred)) != deferred or not isinstance(priorities, list)):
        raise ValueError("目录或暂未译篇号有误")
    omitted = set(deferred)
    queue = [i for i in range(BASE + 1, total + 1) if i not in omitted]
    promoted = set()
    for batch in priorities:
        if not isinstance(batch, dict) or set(batch) != {"before", "order"}:
            raise ValueError("优先批次须声明原断点和先后次序")
        before, order = batch["before"], batch["order"]
        if (type(before) is not int or before not in queue
                or not isinstance(order, list) or not order
                or any(type(i) is not int or not before < i <= total for i in order)
                or len(set(order)) != len(order)
                or set(order) & (omitted | promoted)):
            raise ValueError("优先批次的篇号重复、暂未译或超出可选范围")
        promoted.update(order)
        queue = [i for i in queue if i not in order]
        pos = queue.index(before)
        queue[pos:pos] = order
    return queue


def numbering(plan):
    rows = [p["index"] for p in plan["papers"]]
    total, nxt = plan["current_total"], plan["next_index"]
    queue = schedule(plan)
    if (type(nxt) is not int or any(type(i) is not int for i in rows)
            or rows != queue[:len(rows)]
            or nxt != (queue[len(rows)] if len(rows) < len(queue) else total + 1)):
        raise ValueError("已刊顺序、优先批次与接续篇号不相符")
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
    return "OpenAI-math-" + ranges(sorted(ids), "_", "-") + "-zh"


def title(ids):
    ids = sorted(ids)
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

