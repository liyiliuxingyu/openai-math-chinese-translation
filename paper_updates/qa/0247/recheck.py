"""第 247 篇的有限复算，按普通二元字符串的字典序固定所有选择。

从头计算出现次数与平衡图，重排闭游走，按文中条件寻找记录、连接、
打开有向圈并拼出输出串。用独立的最短路搜索求小实例的精确最优值。
不作渐近复杂度或一般性结论的验证。
"""
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from random import Random


def word(text, a, b):
    assert a <= b
    return ''.join(text[i % len(text)] for i in range(a, b))


def reduce_input(strings):
    return tuple(sorted(s for s in set(strings) if s and
                        all(s == t or s not in t for t in strings)))


def optimum(strings):
    """在“已覆盖集合、当前最长前缀型后缀”上逐层扩展，不使用论文的下界。"""
    prefixes = sorted({s[:j] for s in strings for j in range(len(s)+1)},
                      key=lambda s: (-len(s), s))
    queue = deque([(0, '', '')])
    seen = {(0, '')}
    while queue:
        mask, tail, built = queue.popleft()
        if mask == (1 << len(strings)) - 1:
            return built
        for letter in '01':
            t = tail + letter
            nxt = mask | sum(1 << i for i, s in enumerate(strings) if t.endswith(s))
            suffix = next(s for s in prefixes if t.endswith(s))
            if (nxt, suffix) not in seen:
                seen.add((nxt, suffix))
                queue.append((nxt, suffix, built + letter))
    raise AssertionError(strings)


def blocked(text, s, m):
    """式 (2.1)–(2.3)。每个夹持词中的不同出现位置分别计数。"""
    return sum(m[r] for r in m if len(r) >= len(s)+2 and m[r]
               for j in range(1, len(r)-len(s)) if r.startswith(s, j)
               and r[1:-1] == word(text, 1-j, len(r)-1-j)
               and r[0] != text[-j % len(text)]
               and r[-1] != text[(len(r)-1-j) % len(text)])


def base(strings, stats):
    vertices = {s[i:j] for s in strings for i in range(len(s)+1)
                for j in range(i, len(s)+1)}
    m, constraints = Counter(), defaultdict(set)
    edges = Counter()
    for s in sorted(vertices - {''}, key=lambda x: (-len(x), x)):
        left = sum(m[c+s] for c in '01')
        right = sum(m[s+c] for c in '01')
        forced = max((blocked(t, s, m)+k+1 for t, k in constraints[s]), default=0)
        m[s] = max(left, right, int(s in strings), forced)
        edges[s[:-1], s] += m[s] - left
        edges[s, s[1:]] += m[s] - right
        for p in range(1, len(s)):
            if s[p:] != s[:-p]:
                continue
            stats['periods'] += 1
            if m[s] <= blocked(s[:p], s, m):
                continue
            for k in range(1, (len(s)-1)//p + 1):
                w = s[:-k*p]
                constraints[w].add((s[:p], k))
    return vertices, m, +edges


def balance(edges):
    diff = Counter()
    for (x, y), multiplicity in edges.items():
        assert x[1:] == y or y[:-1] == x
        diff[x] -= multiplicity
        diff[y] += multiplicity
    assert not any(diff.values())


def tour(edges, start):
    adj = defaultdict(list)
    for a, b in sorted(edges.elements(), reverse=True):
        adj[a].append(b)
    stack, walk = [start], []
    while stack:
        if adj[stack[-1]]:
            stack.append(adj[stack[-1]].pop())
        else:
            walk.append(stack.pop())
    walk.reverse()
    assert walk[0] == walk[-1]
    return walk


class Layer:
    def __init__(self, text, widths):
        self.text = text
        self.p = len(text)
        self.widths = widths
        self.windows = [(x, e) for x in range(self.p)
                        for e in range(self.first(x), self.last(x)+1)]
        self.short = min((word(text, a, b) for a, b in self.windows), key=len)
        assert len(self.windows) == 2*self.p

    def last(self, x):
        return x + self.widths[x % self.p]

    def first(self, x):
        return self.last(x-1)


def decompose(edges, m, stats):
    """对每条闭游走，按下行步的首字母读周期，按相位排序离开时的词长。"""
    groups = {}
    rest = edges.copy()
    while rest:
        walk = tour(rest, min(rest)[0])
        rest -= Counter(zip(walk, walk[1:]))
        exits = [x for x, y in zip(walk, walk[1:]) if len(x) > len(y)]
        letters = ''.join(s[0] for s in exits)
        p = next(k for k in range(1, len(letters)+1) if len(letters) % k == 0
                 and letters[k:] == letters[:-k])
        text, offset = min((word(letters, j, j+p), j) for j in range(p))
        bucket = groups.setdefault(text, [[] for _ in range(p)])
        for j, s in enumerate(exits):
            assert s == word(letters, j, j+len(s))
            bucket[(j-offset) % p].append(len(s))
    all_groups = {}
    reproduced, occurrences = Counter(), Counter()
    for text in sorted(groups, key=lambda t: (len(t), t)):
        levels = []
        for widths in zip(*(sorted(row) for row in groups[text]), strict=True):
            layer = Layer(text, widths)
            levels.append(layer)
            for x in range(layer.p):
                assert x <= layer.first(x) <= layer.last(x)
                s = word(text, x, layer.last(x))
                for j in range(1, len(s)+1):
                    occurrences[s[:j]] += 1
                reproduced[s, s[1:]] += 1
                for j in range(layer.first(x)-x, len(s)):
                    reproduced[s[:j], s[:j+1]] += 1
        all_groups[text] = levels
        stats['layers'] += len(levels)
    assert edges == reproduced and occurrences == m
    return all_groups


def route(text, windows, V):
    """有序窗口之间先下行后上行。空隙中的每个字母单独往返。"""
    steps = [word(text, *windows[0])]
    for (a, b), (c, d) in zip(windows, windows[1:]):
        assert a <= c and b <= d
        for _ in range(min(c, b)-a):
            steps.append(steps[-1][1:])
        for x in range(b, c):
            steps.extend([text[x % len(text)], ''])
        assert len(steps[-1]) == max(0, b-c)
        for x in range(max(c, b), d):
            steps.append(steps[-1]+text[x % len(text)])
        assert steps[-1] == word(text, c, d)
    assert steps[0] == steps[-1] and set(steps) <= V
    assert len(steps)-1 == 2*(windows[-1][1]-windows[0][1])
    return steps


def round_trip(s):
    return [s[i:] for i in range(len(s)+1)] + [s[:j] for j in range(1, len(s)+1)]


def band(layers, t, h, V):
    a = layers[-1].first(t)
    b = layers[0].last(t)
    assert a <= b+h
    if b >= a:
        assert all(l.first(t) <= b <= l.last(t) for l in layers)
        return []
    assert all(l.last(t) >= b and l.first(t) <= a for l in layers)
    return route(layers[0].text, [(t, b), (t, a), (t+h, b+h)], V)


def record(text, t, end, layers):
    """返回目标层、对齐后的区间和目标层原坐标相对源坐标的偏移。"""
    w = word(text, t, end)
    assert w
    for target in layers:
        for start, stop in target.windows:
            s = word(target.text, start, stop)
            for j in range(len(s)-len(w)+1):
                if not s.startswith(w, j):
                    continue
                a = t-j
                b = a+len(s)
                shift = start-a
                if target.text == text and shift % len(text) == 0:
                    continue
                if s == word(text, a, b):
                    assert b-a < len(text)+target.p
                    if target.text == text:
                        assert b-a < target.p
                    return target, a, b, shift
    raise AssertionError((text, t, end))

def host_walk(host, requests, V, stats):
    """按第 4 节将同一宿主上的请求成批执行，保留每个子组的对齐偏移。"""
    q = host.p
    j = min(requests, key=lambda s: (len(s), s))
    a, b, shift, ends = requests[j]
    start, stop = a+shift, b+shift
    first = sorted(e+shift for e in ends)
    plan = [(start, e) for e in first] + [(start, stop)]
    T = start+q
    later = []
    for text, (c, d, delta, es) in requests.items():
        if text == j:
            continue
        offset = delta - (c+delta-start)//q*q
        if (c+offset, d+offset) < (start, stop):
            offset += q
        later.append((c+offset, d+offset, text, offset, sorted(es)))
    for x, y, text, offset, es in sorted(later):
        p = len(text)
        assert start <= x <= T and stop <= y <= stop+q
        for e in es:
            end = e+offset
            assert x+p < end <= y-p < T+len(j)
            u, v = min(x+p, T), max(end, stop)
            assert x <= u <= x+p < end <= v <= min(y, end+p)
            plan.append((u, v))
            child = [(u-offset, v-offset), (x-offset+p, e+p), (u-offset+p, v-offset+p)]
            assert word(text, *child[0]) == word(host.text, u, v)
            yield route(text, child, V)
            stats['other_requesters'] += 1
    assert plan[-1][1] < T+len(j) < first[0]+q
    plan.append((T, first[0]+q))
    walk = route(host.text, plan, V)
    yield walk
    contact = min(walk, key=len)
    assert len(contact) < len(j)
    yield round_trip(contact)
    stats['hosts'] += 1


def connect(block, maximal, V):
    """实现计划中的连接，并返回可用于断圈的短接触词。"""
    members, t, collective, target, a, b = block
    A = members[0].text
    p, q = len(A), target.p
    K = p*len(members)
    short = min((l.short for l in members), key=len)
    if not collective:
        end = max(b, members[0].first(a+p))
        assert end <= min(b+p, members[0].last(a+p))
        plan = [(a, b), (a+p, end), (a+p, b+p)]
    elif maximal and len(short) > q:
        assert b-t < q
        x = min(t, a+K)
        F = members[-1].first(x)
        assert b-x < q and b < F <= b+K
        assert all(b < l.first(x) <= F for l in members)
        plan = [(a, b), (x, b), (x, F), (a+K, b+K)]
    else:
        Y = max(b, members[-1].first(a))
        plan = [(a, b)]
        for l in reversed(members):
            x = next(x for x in range(a, a+K+1) if l.last(x) >= Y)
            assert l.first(x) <= Y
            plan.append((x, Y))
        plan.append((a+K, b+K))
    walk = route(A, plan, V)
    contact = min([short] + walk, key=len)
    if maximal:
        assert len(contact) <= q
    return walk, contact


def rotation(block, n):
    members, t = block[:2]
    return word(members[0].text, t, t+n)


def open_cycles(blocks, V, stats):
    owner = {layer: i for i, block in enumerate(blocks) for layer in block[0]}
    assert len(owner) == sum(len(b[0]) for b in blocks)
    unseen = set(range(len(blocks)))
    while unseen:
        path = []
        k = min(unseen)
        while k in unseen:
            path.append(k)
            unseen.remove(k)
            k = owner.get(blocks[k][3])
        if k in path:
            loop = path[path.index(k):]
            path = path[:path.index(k)]
            stats['loops' if len(loop) == 1 else 'cycles'] += 1
            if len(loop) == 1:
                skip = k
                _, _, _, target, a, b = blocks[k]
                contact = word(blocks[k][0][0].text, a, b)
                assert len(contact) < target.p
            else:
                width = 2*max(blocks[i][0][0].p for i in loop)
                keep = max(loop, key=lambda i: rotation(blocks[i], width))
                skip = owner[blocks[keep][3]]
                assert skip != keep
                walk, contact = connect(blocks[keep], True, V)
                yield walk
                for i in loop:
                    if i not in (keep, skip):
                        yield connect(blocks[i], False, V)[0]
            members, t = blocks[skip][:2]
            period = members[0].p
            assert len(contact) <= period
            yield band(members, t, (len(members)-1)*period, V)
            yield round_trip(contact)
        for i in reversed(path):
            yield connect(blocks[i], False, V)[0]


def additions(groups, V, m, stats):
    layers = [l for group in groups.values() for l in group]
    requests = defaultdict(dict)
    blocks = []
    for A, group in groups.items():
        p = len(A)
        baseline = -1
        recipients = set()
        for i, l in enumerate(group):
            if l in requests:
                yield from host_walk(l, requests.pop(l), V, stats)
                baseline = i
                recipients.add(l)
        if baseline >= 0:
            base_layer = group[baseline]
            a, h = min(base_layer.windows, key=lambda w: w[1]-w[0])
            assert h-a < 2*p
            for l in group[:baseline]:
                if l in recipients:
                    continue
                if len(l.short) <= p:
                    yield round_trip(l.short)
                else:
                    e = min(l.last(a), h)
                    assert p < e-a <= h-a
                    yield route(A, [(a, h), (a+p, e+p), (a+p, h+p)], V)
        upper = group[baseline+1:]
        n = len(upper)
        if not n:
            continue
        t = max(range(p), key=lambda x: word(A, x, x+p))
        H = upper[-1].first(t)
        if H-t <= n*p:
            yield round_trip(word(A, t, H))
            continue
        if baseline >= 0 and base_layer.last(t) >= H-n*p:
            yield band([base_layer]+upper, t, n*p, V)
            continue
        k = next(k for k in range(1, n+1) if sum(l.last(t) >= H-k*p for l in group) <= k)
        K = k*p
        stats['records'] += 1
        assert upper[-k].last(t) >= H-(k-1)*p
        v, w = word(A, t, H), word(A, t, H-K)
        template = word(A, t, t+p)
        assert m[v] > blocked(template, v, m)
        assert m[w] >= blocked(template, w, m)+k+1
        D, a, b, shift = record(A, t, H-K, layers)
        high, low = upper[-1].first(a), upper[-k].last(a)
        assert high <= min(low+K, b+K)
        if low+K >= b:
            blocks.append((upper[-k:], t, True, D, a, b))
            stats['collective'] += 1
            upper = upper[:-k]
        for l in upper:
            e = l.first(a)
            assert e <= b
            if len(l.short) <= p:
                yield round_trip(l.short)
            elif l.last(a)+p >= b:
                blocks.append(([l], t, False, D, a, b))
                stats['individual'] += 1
            else:
                assert D.p > p and a+p < e < b-p
                requests[D].setdefault(A, (a, b, shift, []))[3].append(e)
                stats['requests'] += 1
    assert not requests
    yield from open_cycles(blocks, V, stats)

def check(strings, stats):
    reduced = reduce_input(strings)
    best = optimum(reduced)
    assert all(s in best for s in strings)
    stats['instances'] += 1
    if not reduced:
        assert not best
        return
    V, m, edges = base(reduced, stats)
    for s, count in m.items():
        assert count <= sum(best.startswith(s, j) for j in range(len(best)))
    W = m['0'] + m['1']
    assert W <= len(best) <= sum(map(len, reduced))
    assert sum(edges.values()) == 2*W
    balance(edges)
    groups = decompose(edges, m, stats)
    assert sum(len(A)*len(ls) for A, ls in groups.items()) == W
    for walk in additions(groups, V, m, stats):
        if walk:
            assert walk[0] == walk[-1] and set(walk) <= V
            edges.update(zip(walk, walk[1:]))
    balance(edges)
    walk = tour(edges, '')
    assert Counter(zip(walk, walk[1:])) == edges
    output = ''.join(y[-1] for x, y in zip(walk, walk[1:]) if len(y) > len(x))
    assert all(s in output for s in strings)
    assert len(best) <= len(output) <= 2*W
    stats['edges'] += len(walk)-1
    stats['strict'] += int(W < len(best))



def local_examples():
    """单独构造窗口，测试多请求、内部连接、单层连接和断圈的局部步骤。"""
    V = {''.join(a) for k in range(7) for a in product('01', repeat=k)}
    host = Layer('00001111', (4,)*8)
    stats = Counter()
    req = {'0': (0, 4, 0, [2, 3]), '1': (0, 4, 4, [2])}
    walks = list(host_walk(host, req, V, stats))
    assert stats['other_requesters'] == stats['hosts'] == 1
    assert sum(len(w)-1 for w in walks) <= 2*(8+3)
    assert {'00', '000', '11', '0000', ''} <= set().union(*walks)
    low = Layer('01', (2, 2))
    high = Layer('01', (6, 6))
    joined = band([low, high], 1, 4, V)
    assert len(joined) == 9 and '10' in joined and '10101' in joined
    # 给两个周期为 3 的层指定以窗口 01 为接触点的单层连接，单测第 6 节。
    x = Layer('001', (3, 3, 3))
    y = Layer('011', (3, 3, 3))
    links = [([x], 2, False, y, 1, 3), ([y], 1, False, x, 0, 2)]
    opened = list(open_cycles(links, V, stats))
    assert stats['cycles'] == 1
    assert sum(max(0, len(w)-1) for w in opened) <= 12
    assert '' in set().union(*opened)
    # 对两个方向都核对单层连接本身；断圈只会保留其中一条。
    for block in links:
        walk, contact = connect(block, True, V)
        assert len(walk) == 7 and walk[0] == '01' and contact == ''
        assert walk[0] == word(block[3].text, *((0, 2) if block[3] is y else (1, 3)))
        assert any(word(block[0][0].text, a, b) in walk for a, b in block[0][0].windows)


def instances():
    yield ('',)
    yield ('', '0', '001', '001', '1')
    small = sorted(''.join(a) for n in range(1, 4) for a in product('01', repeat=n))
    for size in range(1, len(small)+1):
        for sample in combinations(small, size):
            if reduce_input(sample) == sample:
                yield sample
    for n in range(2, 11):
        yield ('0'*n,)
        yield ('01'*n, '10'*n)
    yield ('111011111', '1111101')
    yield ('1011111', '111110111')
    yield ('111011111', '111101')
    yield ('010101', '10100', '101010')
    yield ('0011001', '0100', '100110')
    yield ('01101101', '110110110', '11111')
    rng = Random(247)
    for _ in range(256):
        yield tuple(''.join(rng.choices('01', k=rng.randrange(2, 10)))
                    for _ in range(rng.randrange(1, 6)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请启用断言")
    stats = Counter()
    local_examples()
    for sample in instances():
        try:
            check(sample, stats)
        except Exception:
            print('输入', sample)
            raise
    assert (stats['instances'], stats['periods'], stats['layers'], stats['records'],
            stats['requests'], stats['hosts'], stats['collective'], stats['strict'],
            stats['edges']) == (671, 7952, 901, 8, 3, 3, 5, 332, 13428)
    print(dict(stats))

