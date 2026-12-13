"""Adversarial tests of states not necessarily reached from the chosen root."""
from itertools import product
from pathlib import Path
from collections import Counter
import json
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from cayley import _Node

if not __debug__:
    raise RuntimeError("Assertions are required; omit -O.")


def node(weights):
    # Stable canonical names for components and for all individual labels.
    k = len(weights)-1
    c = list(range(k+1))
    for i,w in enumerate(weights):
        c.extend([i]*(w-1))
    return _Node(tuple(range(1,k+1)),tuple(c),tuple(c))


def completions(d):
    # Independently follow fixed and free arcs on ordinary labels to the root.
    n=len(d.fixed)
    out=set()
    for edges in product(range(n), repeat=len(d.free)):
        p=list(d.fixed)
        for x,u in zip(d.free,edges):
            p[x]=u
        for x in d.free:
            u=x
            for _ in range(n):
                if u==0:
                    break
                u=p[u]
            if u:
                break
        else:
            out.add(tuple(p))
    return out


def paths(d,allowed):
    out=d.exterior()
    if len(out)==1:
        for x in d.free:
            for b in allowed:
                if b[x]!=0 and sum(b[u]==0 for u in d.free)==1:
                    yield d.star(x,0), b
    else:
        for c in out:
            a=d.fill(c)
            for b in allowed:
                if a!=b:
                    yield a,b


def path(d,a,b,stats):
    big=len(d.exterior())
    if len(d.free)==1 or (len(d.free)==2 and big<=2):
        if len(d.free)==2 and big==2:
            c=a[d.free[0]]
            other,=(t for t in d.exterior() if t!=c)
            x,y=next((i,j) for i,j in (d.free,d.free[::-1])
                     if b[i] in (c,other) and b[j]!=c)
            stats['grid_'+str(int(b[x]==c))+str(int(b[y]==other))]+=1
        return d.terminal(a,b)
    x,blocks=d.split(a,b)
    ans=[]
    for t,width,k,u,v,rev in blocks:
        if rev:
            stats['reversed_mixed_bridges']+=1
        block=path(k,u,v,stats)
        assert block[0]==u and block[-1]==v
        assert all(f[x]==t for f in block)
        assert len(block)==width
        ans.extend(reversed(block) if rev else block)
    return ans


def check(weights,stats):
    d=node(weights)
    allowed=completions(d)
    assert len(allowed)==d.count()==weights[0]*sum(weights)**(len(weights)-2)
    stats['weight_profiles']+=1
    for a,b in paths(d,allowed):
        walk=path(d,a,b,stats)
        assert walk[0]==a and walk[-1]==b
        assert len(walk)==len(allowed) and set(walk)==allowed
        for p,q in zip(walk,walk[1:]):
            assert sum(i!=j for i,j in zip(p,q))==1
        stats['paths']+=1
        stats['visits']+=len(walk)


def main():
    stats=Counter()
    small={w for k in (1,2,3) for w in product(range(1,7),repeat=k+1)
           if sum(w)<=6 and (k>=2 or w[0]>=2)}
    stress={(q,u,v) for q in (1,2) for u in range(1,6) for v in range(1,6)}
    for weights in sorted(small|stress):
        check(weights,stats)
    for key in ('grid_00','grid_01','grid_10','grid_11','reversed_mixed_bridges'):
        assert stats[key]>0
    print(json.dumps(stats,sort_keys=True,indent=2))


if __name__=='__main__':
    main()
