"""Reference implementation of Uniform.theorem_nine on simple graphs.

Use integer labels 0..n-1. Iteration order breaks all ties except winning
slot (smallest index). The PRNG is injectable. Uniform independent draws
are an assumption about the sampler in the probability interpretation.
"""
import random
from collections import defaultdict


def adj(n, edges):
    a = [[] for _ in range(n)]
    for u, v in edges:
        a[u].append(v)
    return a


def reach(a, s):
    seen, todo = {s}, [s]
    while todo:
        for v in a[todo.pop()]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return seen


def answers(n, edges, pairs):
    a = adj(n, edges)
    return {(s, t) for s in {s for s, _ in pairs}
            for t in reach(a, s) if (s, t) in pairs}


def prune(n, edges, pairs):
    h = set(edges)
    keep = answers(n, h, pairs)
    for e in list(h):
        h.remove(e)
        if answers(n, h, pairs) != keep:
            h.add(e)
    return h


def contract(n, edges):
    a, r = adj(n, edges), adj(n, ((v, u) for u, v in edges))
    seen, order = [False] * n, []
    for s in range(n):
        if seen[s]:
            continue
        seen[s] = True
        stack = [(s, iter(a[s]))]
        while stack:
            u, it = stack[-1]
            v = next(it, None)
            if v is None:
                order.append(u)
                stack.pop()
            elif not seen[v]:
                seen[v] = True
                stack.append((v, iter(a[v])))
    comp, skeleton, roots = [-1] * n, set(), []
    seen = [False] * n
    for s in reversed(order):
        if comp[s] >= 0:
            continue
        i = len(roots)
        roots.append(s)
        comp[s] = i
        todo = [s]
        while todo:
            u = todo.pop()
            for v in r[u]:
                if comp[v] < 0:
                    comp[v] = i
                    skeleton.add((v, u))
                    todo.append(v)
        seen[s] = True
        todo = [s]
        while todo:
            u = todo.pop()
            for v in a[u]:
                if comp[v] == i and not seen[v]:
                    seen[v] = True
                    todo.append(v)
                    skeleton.add((u, v))
    realize = {}
    for u, v in edges:
        if comp[u] != comp[v]:
            assert comp[u] < comp[v]
            realize[comp[u], comp[v]] = (u, v)
    return comp, skeleton, realize


class DAG:
    """Mutable graph with dense sampling and adjacency arrays."""
    def __init__(self, n, edges, pairs):
        self.edges = list(edges)
        self.live = list(range(len(edges)))
        self.loc = self.live.copy()
        self.pos = self.live.copy()
        self.out = [[] for _ in range(n)]
        self.targets = defaultdict(set)
        for s, t in pairs:
            self.targets[s].add(t)
        active = [False] * n
        for e, (u, v) in enumerate(self.edges):
            assert u < v
            self.pos[e] = len(self.out[u])
            self.out[u].append(e)
            active[u] = active[v] = True
        self.order = [v for v in range(n) if active[v]]
        self.n = n
        self.pairs = pairs

    def erase(self, e):
        for array, where in ((self.live, self.loc), (self.out[self.edges[e][0]], self.pos)):
            i, last = where[e], array.pop()
            if last != e:
                array[i], where[last] = last, i

    def graph(self):
        return {self.edges[e] for e in self.live}

    def counts(self):
        # Sparse dictionaries include an artificial support for the source.
        result = {}
        for s in self.targets:
            d = defaultdict(int, {s: 1})
            for u in self.order:
                if d[u]:
                    for e in self.out[u]:
                        d[self.edges[e][1]] += 1
            result[s] = d
        return result

    def detect(self, b):
        """Persistent edge stacks, represented by indices in a jump table."""
        blocked, paints = set(), 0
        for s, targets in self.targets.items():
            up, depth, label = [[0]*b], [0], [None]
            def meet(x, y):
                if depth[y] > depth[x]:
                    x, y = y, x
                for j in reversed(range(b)):
                    if depth[x] - depth[y] >= 1 << j:
                        x = up[x][j]
                if x == y:
                    return x
                for j in reversed(range(b)):
                    if up[x][j] != up[y][j]:
                        x, y = up[x][j], up[y][j]
                return up[x][0]
            top = {s: 0}
            for u in self.order:
                if u not in top:
                    continue
                for e in self.out[u]:
                    v = self.edges[e][1]
                    x, parent = len(up), top[u]
                    label.append(e)
                    depth.append(depth[parent]+1)
                    ptr = [parent]
                    for j in range(b-1):
                        ptr.append(up[ptr[j]][j])
                    up.append(ptr)
                    top[v] = meet(top[v], x) if v in top else x
            marked = set()
            for v in targets:
                x = top.get(v, 0)
                paints += 1
                while x and label[x] not in marked:
                    marked.add(label[x])
                    paints += 1
                    x = up[x][0]
            blocked.update(marked)
        return blocked, paints

    def trial(self, d, e, journal):
        """One yield per probe or removed active incidence. Final yield is Boolean."""
        u, v = self.edges[e]
        ok = True
        for i, (s, targets) in enumerate(self.targets.items(), 1):
            last = i == len(self.targets)
            work = []
            if d[s][u]:
                work.append([None, 0])
            yield ok if last and not work else None
            while work:
                w, j = work[-1]
                if w is None:
                    t = v
                    work.pop()
                else:
                    t = self.edges[self.out[w][j]][1]
                    if j + 1 == len(self.out[w]):
                        work.pop()
                    else:
                        work[-1][1] += 1
                d[s][t] -= 1
                assert d[s][t] >= 0
                journal.append((s, t))
                if not d[s][t]:
                    ok &= t not in targets
                    if self.out[t]:
                        work.append([t, 0])
                yield ok if last and not work else None

    def row(self, replicas, draws, debug):
        k = len(draws)
        logs = [[] for _ in draws]
        jobs = [self.trial(d, e, log) for d, e, log in zip(replicas, draws, logs)]
        tasks = list(range(k))
        ticks = [0]*k
        win = None
        while tasks and win is None:
            more = []
            for i in tasks:
                ticks[i] += 1
                end = next(jobs[i])
                if end is None:
                    more.append(i)
                elif end and win is None:
                    win = i
            tasks = more
        if debug:
            old = self.graph()
            def spec(g):
                a = adj(self.n, g)
                reached = {s: reach(a, s) for s in self.targets}
                return (sum(u in vs for vs in reached.values() for u, _ in g),
                        {(s,t) for s,t in self.pairs if t in reached[s]})
            energy, demands = spec(old)
            costs, good = [], []
            for i, e in enumerate(draws):
                after, surviving = spec(old - {self.edges[e]})
                costs.append(len(self.targets) + energy - after)
                if demands == surviving:
                    good.append((costs[-1], i))
            assert win == (min(good)[1] if good else None)
            assert ticks == ([min(t, costs[win]) for t in costs] if good else costs)
        if win is None:
            return False, k + sum(ticks)
        for d, log in zip(replicas, logs):
            for s, t in reversed(log):
                d[s][t] += 1
            for s, t in logs[win]:
                d[s][t] -= 1
        self.erase(draws[win])
        if debug:
            truth = self.counts()
            assert all(d == truth for d in replicas)
        return True, k + 2*sum(ticks) + k*ticks[win]


def preserver(n, edges, pairs, c=1, rng=random, debug=False):
    edges, pairs = set(edges), set(pairs)
    assert c >= 0 and n >= 0
    assert all(0 <= v < n for e in edges | pairs for v in e)
    b = max(1, n.bit_length())
    k = (c+2)*b
    info = dict(charge=0, slow=False, rows=0, k=k, audited=False)
    if not pairs or n < 2 or not edges:
        return set(), info
    comp, skeleton, realize = contract(n, edges)
    q = {(comp[s], comp[t]) for s,t in pairs}
    d = DAG(n, realize, q)
    if d.live:
        replicas = [d.counts() for _ in range(k)]
    while d.live:
        draws = [d.live[rng.randrange(len(d.live))] for _ in range(k)]
        ok, cost = d.row(replicas, draws, debug)
        info['charge'] += cost
        info['rows'] += 1
        if not ok:
            info['audited'] = True
            blocked, paints = d.detect(b)
            info['charge'] += len(d.live)*len(d.targets)*(10*b+12) + len(q) + paints
            if debug:
                g = d.graph()
                needed = answers(n, g, q)
                assert blocked == {e for e in d.live if answers(n, g-{d.edges[e]}, q) != needed}
            info['slow'] = len(d.live) > 2*len(blocked)
            break
    h = prune(n, d.graph(), q) if info['slow'] else d.graph()
    result = skeleton | {realize[e] for e in h}
    if debug:
        assert result <= edges and answers(n, result, pairs) == answers(n, edges, pairs)
        assert len(skeleton) <= 2*n and len(h) <= 2*len(prune(n, h, q))
        assert info['charge'] <= (8*k+10*b+13)*len(edges)*len({s for s,t in pairs}) + 2*len(pairs)
    return result, info
