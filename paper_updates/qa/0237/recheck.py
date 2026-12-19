"""第 237 篇第 9、10 节的有限归约复算。译库另写，不是上游验证程序。
枚举小图的边子集，并在构造出的辅助图上独立用回溯法找完美匹配。
只检验有限实例的存在性与见证解码，不执行文中的近线性随机化算法。
"""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def verify_terms():
    """两种语言各自保留关键计数和弧的端点次序。"""
    for folder in ("original/0237/build", "translated/0237"):
        texts = ROOT / folder / "sections"
        for chapter, terms in [
            ("09-uniformization", ("$2i-1,2i$", "$2j-1,2j$", "$b=n-2k$",
                                   "$2r-1$", r"$u_{\mathrm{out}}v_{\mathrm{in}}$")),
            ("10-f-factors", ("$b_v=d_v-f(v)$", "$x_{u,e}$", "$x_{v,e}$",
                              r"$a_{\mathrm{out}}a'_{\mathrm{in}}$", "$d_v-b_v=f(v)$")),
        ]:
            text = "".join((texts / (chapter + ".tex")).read_text(encoding="utf8").split())
            for term in terms:
                assert term in text, (folder, chapter, term)


class Graph:
    """按顶点编号记录邻接位集，保存用于解码的边标号。"""

    def __init__(self):
        self.adj = []
        self.labels = {}

    def vertex(self):
        self.adj.append(0)
        return len(self.adj) - 1

    def edge(self, u, v, label=None):
        assert u != v and not self.adj[u] & (1 << v)
        self.adj[u] |= 1 << v
        self.adj[v] |= 1 << u
        self.labels[min(u, v), max(u, v)] = label

    def switch(self, s):
        """每个位置用两个顶点及一条闲置边实现。首尾相同时也有两个顶点。"""
        def pair():
            x, y = self.vertex(), self.vertex()
            self.edge(x, y)
            return x, y
        if s == 1:
            x, y = pair()
            return [x], [y]
        inputs, outputs = [pair() for _ in range(s)], [pair() for _ in range(s)]
        for _ in range(2):
            a, b = self.switch(s // 2)
            for i in range(s):
                self.edge(inputs[i][1], a[i // 2])
                self.edge(b[i // 2], outputs[i][0])
        return [x for x, _ in inputs], [y for _, y in outputs]

    def attach(self, vertices, sinks):
        if not vertices:
            assert sinks == 0
            return
        s = 1 << (len(vertices) - 1).bit_length()
        inputs, outputs = self.switch(s)
        for v, x in zip(vertices, inputs):
            self.edge(v, x)
        for y in outputs[:sinks]:
            self.edge(y, self.vertex())

    def subcubic(self):
        """按原边的出现次序，将关联分配给路径上的奇数位置。"""
        if 0 in self.adj:
            return None
        reduced = Graph()
        ports = []
        for nb in self.adj:
            path = [reduced.vertex() for _ in range(2 * nb.bit_count() - 1)]
            for x, y in zip(path, path[1:]):
                reduced.edge(x, y)
            ports.append(iter(path[::2]))
        for (x, y), label in self.labels.items():
            reduced.edge(next(ports[x]), next(ports[y]), label)
        assert max(map(int.bit_count, reduced.adj), default=0) <= 3
        return reduced

    def perfect(self):
        """在最小剩余度数的顶点处分支。None 与合法空匹配分别处理。"""
        @lru_cache(maxsize=None)
        def find(mask):
            if not mask:
                return ()
            if mask.bit_count() % 2:
                return None
            left, best = mask, len(self.adj) + 1
            while left:
                low = left & -left
                v = low.bit_length() - 1
                available = self.adj[v] & mask
                degree = available.bit_count()
                if not degree:
                    return None
                if degree < best:
                    best, x, options = degree, v, available
                    if degree == 1:
                        break
                left ^= low
            while options:
                low = options & -options
                y = low.bit_length() - 1
                rest = find(mask ^ low ^ (1 << x))
                if rest is not None:
                    return ((min(x, y), max(x, y)),) + rest
                options ^= low
            return None

        match = find((1 << len(self.adj)) - 1)
        find.cache_clear()
        if match is None:
            return None
        assert sorted(v for edge in match for v in edge) == list(range(len(self.adj)))
        return [self.labels[e] for e in match if self.labels[e] is not None]


def edge_subsets(edges):
    for k in range(len(edges) + 1):
        yield from combinations(edges, k)


def degrees(n, edges):
    ds = [0] * n
    for u, v in edges:
        ds[u] += 1
        ds[v] += 1
    return tuple(ds)


def test_small_graphs():
    graphs = cardinalities = factors = matched = realized = 0
    for n in range(1, 5):
        for edges in edge_subsets(list(combinations(range(n), 2))):
            graphs += 1
            signatures = {degrees(n, selected) for selected in edge_subsets(edges)}
            sizes = {sum(sig) // 2 for sig in signatures if max(sig) <= 1}
            for k in range(n // 2 + 1):
                graph = Graph()
                original = [graph.vertex() for _ in range(n)]
                for edge in edges:
                    graph.edge(*edge, label=edge)
                graph.attach(original, n - 2 * k)
                reduced = graph.subcubic()
                for witness in (graph.perfect(), None if reduced is None else reduced.perfect()):
                    assert (witness is not None) == (k in sizes), (n, edges, k)
                    if witness is not None:
                        assert len(witness) == k and set(witness) <= set(edges)
                        assert max(degrees(n, witness)) <= 1
                cardinalities += 1
                matched += k in sizes
            degree = degrees(n, edges)
            for f in product(*(range(d + 1) for d in degree)):
                graph = Graph()
                ports = [[] for _ in range(n)]
                for u, v in edges:
                    x, y = graph.vertex(), graph.vertex()
                    graph.edge(x, y, (u, v))
                    ports[u].append(x)
                    ports[v].append(y)
                for v in range(n):
                    graph.attach(ports[v], degree[v] - f[v])
                witness = graph.perfect()
                assert (witness is not None) == (f in signatures), (n, edges, f)
                if witness is not None:
                    assert len(set(witness)) == len(witness) and set(witness) <= set(edges)
                    assert degrees(n, witness) == f
                    realized += 1
                factors += 1
    return graphs, cardinalities, matched, factors, realized


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("须启用 Python 断言")
    verify_terms()
    counts = test_small_graphs()
    assert counts == (75, 213, 183, 3194, 735), counts
    print("graphs, k cases, feasible k, f cases, feasible f =", counts)
