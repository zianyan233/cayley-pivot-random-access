"""Independent Prüfer oracle and exact cyclic-pivot/random-access tests."""
from itertools import product
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cayley import rank, route, unrank

if not __debug__:
    raise RuntimeError("Assertions are required; omit -O.")


def prufer(word):
    """Decode by deleting least leaves, then orient by a fresh traversal."""
    n = len(word) + 2
    deg = [1]*n
    adj = [set() for _ in range(n)]
    for v in word:
        deg[v] += 1
    for v in word:
        u = deg.index(1)
        adj[u].add(v)
        adj[v].add(u)
        deg[u] -= 1
        deg[v] -= 1
    x, y = (i for i,d in enumerate(deg) if d==1)
    adj[x].add(y)
    adj[y].add(x)
    parents = [0] + [None]*(n-1)
    stack = [0]
    while stack:
        v = stack.pop()
        for w in adj[v]:
            if parents[w] is None:
                parents[w] = v
                stack.append(w)
    assert None not in parents
    return tuple(parents)


def edges(p):
    return {frozenset((v,p[v])) for v in range(1,len(p))}


def pivot(p,q):
    a, b = edges(p), edges(q)
    remove, = a-b
    add, = b-a
    assert len(remove)==len(add)==2 and len(remove & add)==1


def prefix_tests(routes,n):
    # Test every prefix class is an interval, and that zero-padding
    # cannot make two full codewords equal.
    last = {}
    packed = set()
    lengths = []
    for i,bits in enumerate(routes):
        assert len(bits)<=n**4
        lengths.append(len(bits))
        mask = 0
        for j,bit in enumerate(bits):
            assert bit in (0,1)
            mask |= (bit << j)
            key = (j,mask)
            assert last.get(key,i-1)==i-1
            last[key]=i
        assert mask not in packed
        packed.add(mask)
    return {"max_probes":max(lengths), "nonempty_route_prefixes":len(last)}


def full(n):
    N = n**(n-2)
    oracle = {prufer(word) for word in product(range(n),repeat=n-2)}
    assert len(oracle)==N
    all_trees = {frozenset(edges(p)) for p in oracle}
    assert len(all_trees)==N
    begin = unrank(n,0)
    previous = None
    codes = []
    for i in range(N):
        p = unrank(n,i)
        oracle.remove(p)
        all_trees.remove(frozenset(edges(p)))
        assert rank(p)==i
        if previous is not None:
            assert sum(a!=b for a,b in zip(previous,p))==1
            pivot(previous,p)
        codes.append(route(p))
        previous=p
    assert not oracle and not all_trees
    pivot(previous,begin)
    return {"n":n,"trees":N,"pivots":N,**prefix_tests(codes,n)}


def larger(n):
    N = n**(n-2)
    checks = set((0,1,2,N-1,N-2,N//2,N//3))
    for k in range(1,10):
        checks.add(k*N//10)
    for i in checks:
        p = unrank(n,i)
        assert rank(p)==i
        pivot(p,unrank(n,(i+1)%N))
    words = [(z,)*(n-2) for z in (0,1,n-1)]
    words.append(tuple(range(n-2)))
    words.append(tuple((i*i+i+1)%n for i in range(n-2)))
    for w in words:
        p = prufer(w)
        assert unrank(n,rank(p))==p
    return {"n":n,"rank_probes":len(checks),"word_probes":len(words)}


if __name__=='__main__':
    print(json.dumps({"complete":[full(n) for n in range(3,8)],
                      "probes":[larger(n) for n in (8,11,16,32,64)]},
                     indent=2,sort_keys=True))
