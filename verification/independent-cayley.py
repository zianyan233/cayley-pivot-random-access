from heapq import heapify, heappop, heappush
from itertools import product
from random import Random
from cayley import unrank, rank, route

def parent_of(n, code):
    d=[1]*n
    for x in code:
        d[x]+=1
    q=[v for v in range(n) if d[v]==1]
    heapify(q)
    nbr=[[] for _ in range(n)]
    for x in code:
        y=heappop(q)
        nbr[x].append(y)
        nbr[y].append(x)
        d[x]-=1
        if d[x]==1:
            heappush(q,x)
    x,y=q
    nbr[x].append(y)
    nbr[y].append(x)
    a=[-1]*n
    a[0]=0
    todo=[0]
    for v in todo:
        for u in nbr[v]:
            if a[u]<0:
                a[u]=v
                todo.append(u)
    return tuple(a)

def edges(p):
    return {(min(i,j),max(i,j)) for i,j in enumerate(p) if i}
def check_adj(p,q):
    e,f=edges(p),edges(q)
    a,=e-f
    b,=f-e
    assert set(a)&set(b)

size=0
for n in range(3,8):
    routes={}
    counter=n**(n-2)
    ls=[None]*counter
    for word in product(range(n),repeat=n-2):
        p=parent_of(n,word)
        k=rank(p)
        assert ls[k] is None and unrank(n,k)==p
        ls[k]=p
    for k,p in enumerate(ls):
        q=ls[(k+1)%counter]
        check_adj(p,q)
        if k+1<counter:
            assert sum(a!=b for a,b in zip(p,q))==1
        v=route(p)
        for j in range(len(v)+1):
            w=v[:j]
            assert routes.get(w,k-1)==k-1
            routes[w]=k
    size+=counter
rng=Random(53794486)
tested=0
for n in [8,11,19,31,64,103,160]:
    m=n**(n-2)
    for j in [0,1,m-2,m-1,m//2]+[rng.randrange(m) for _ in range(70)]:
        p=unrank(n,j)
        assert rank(p)==j
        check_adj(p,unrank(n,(j+1)%m))
        p2=parent_of(n,[rng.randrange(n) for _ in range(n-2)])
        assert unrank(n,rank(p2))==p2
        tested+=1
print(size, "exhaustive trees +",tested,"larger random and boundary trials passed")
