"""Polynomial random access to a cyclic pivot listing of trees of K_n.

Names are 0,...,n-1, root 0. A tree is a tuple giving the parent of each
vertex, with parent[0]=0. Indices are zero based. The only dependencies
are in the Python standard library.
"""
from dataclasses import dataclass


def _branch_bits(index, size):
    """First-child test followed by second-child test, etc."""
    assert 0 <= index < size
    return (0,) * index + ((1,) if index+1 < size else ())



def _replace(p, x, t):
    return p[:x] + (t,) + p[x+1:]


def _prioritize(items, first, last=None):
    assert first in items
    if last is not None:
        assert last in items and first != last
    return [first] + [t for t in items if t not in (first,last)] + (
        [] if last is None else [last])


@dataclass(frozen=True)
class _Node:
    free: tuple
    colour: tuple
    fixed: tuple

    def exterior(self):
        active = [False]*len(self.colour)
        for i in self.free:
            active[i]=True
        return [i for i,c in enumerate(self.colour) if not active[c]]

    def child(self,x,t):
        z = self.colour[t]
        assert z != x and x in self.free
        return _Node(tuple(a for a in self.free if a!=x),
                     tuple(z if i==x else i for i in self.colour), _replace(self.fixed,x,t))

    def make(self,h):
        out = list(self.fixed)
        for i in self.free:
            out[i]=h(i)
        return tuple(out)

    def fill(self,t):
        return self.make(lambda _:t)

    def star(self,x,r):
        return self.make(lambda i:r if i==x else x)

    def count(self):
        return len(self.exterior()) * len(self.colour)**(len(self.free)-1)

    def terminal_blocks(self,a,b):
        """Return (forward list, reversed flag) pairs for the small base cases."""
        roots = self.exterior()
        if len(self.free)==1:
            x, = self.free
            line = [self.fill(c) for c in _prioritize(roots,a[x],b[x])]
            return [(line[:-1],False), (line[-1:],False)]
        assert len(self.free)==2
        if len(roots)==1:
            r, = roots
            x,y = sorted(self.free,key=lambda i:a[i]!=r)
            X = [i for i,c in enumerate(self.colour) if c==x]
            Y = [i for i,c in enumerate(self.colour) if c==y]
            return [([_replace(self.fill(r),y,u) for u in _prioritize(X,x)],False),
                    ([self.fill(r)],False),
                    ([_replace(self.fill(r),x,v) for v in _prioritize(Y,b[x])],True)]

        assert len(roots)==2
        c = a[self.free[0]]
        d = next(r for r in roots if r!=c)
        x,y = next((x,y) for x,y in (self.free,self.free[::-1])
                   if b[x] in roots and b[y]!=c)
        X = [i for i,z in enumerate(self.colour) if z==x]
        Y = [i for i,z in enumerate(self.colour) if z==y]
        X = _prioritize(X, x if b[y]==d else b[y])
        Y = _prioritize(Y,y)
        C = lambda u,v: self.make(lambda i:u if i==x else v)
        blocks = [[C(c,c)], [C(c,d)], [C(d,c)], [C(d,d)],
                  [C(c,u) for u in X], [C(d,u) for u in X],
                  [C(v,c) for v in Y], [C(v,d) for v in Y]]
        order = {
            (True,True):    [0,-4, 5, 2,-6, 7, 3, 1],
            (True,False):   [0, 6, 2, 5, 3, 7, 1,-4],
            (False,True):   [0,-6, 7, 1,-4, 5, 2, 3],
            (False,False):  [0, 4, 1,-7, 6, 2, 3,-5],
        }[b[x]==c,b[y]==d]
        return [(blocks[abs(j)],j<0) for j in order]

    def terminal(self,a,b):
        return [f for group,rev in self.terminal_blocks(a,b)
                for f in (reversed(group) if rev else group)]

    def scheme(self,a,b):
        """Make O(n) constant-size boundary descriptions, not their arrays."""
        R = self.exterior()
        if len(R)==1:
            r, = R
            x, = [i for i in self.free if a[i]==r]
            assert a==self.star(x,r) and b[x]!=r
        else:
            c = a[self.free[0]]
            assert c in R and a==self.fill(c)
            x = next(i for i in self.free if b[i]!=c)
        rest = [i for i in self.free if i!=x]
        options = [i for i,z in enumerate(self.colour) if z!=x]
        order = _prioritize(options,a[x],b[x])
        m = len(order)
        assert len(rest)>0 and m>=3

        if len(R)==1:
            z, = [i for i in rest if b[i]==r]
            anchors = []
            for _ in range(m-1):
                z = next(i for i in rest if i!=z)
                anchors.append(('star',z,r))
            anchors.reverse()
        else:
            anchors = []
            last = c
            for i in range(m-1):
                t = next(z for z in R if z!=last)
                if i==m-2 and all(b[j]==t for j in rest):
                    u = next((z for z in R if z not in (t,last)),None)
                    if u is None:
                        assert len(rest)>=2
                        anchors.append(('mixed',t,last))
                        break
                    t = u
                anchors.append(('fill',t,t))
                last = t

        boundaries = [('given',a,None)]+anchors+[('given',b,None)]
        w = self.colour.count(x)
        outside = [False]*len(self.colour)
        for i in R:
            outside[i]=True
        masses = [len(R)+(w if outside[t] else 0) for t in order]
        assert sum(masses)==len(self.colour)*len(R)
        return x, order, masses, boundaries

    def arm(self,scheme,j):
        x, order, _, bounds = scheme
        child = self.child(x,order[j])

        def at(desc):
            tag,u,v = desc
            if tag=='given':
                return _replace(u,x,order[j])
            if tag=='star':
                return child.star(u,v)
            if tag=='mixed':
                return _replace(child.fill(u),child.free[0],v)
            assert tag=='fill'
            return child.fill(u)

        entry,last = at(bounds[j]),at(bounds[j+1])
        reverse = bounds[j][0]=='mixed'
        if reverse:
            assert j==len(order)-1
            entry,last = last,entry
        assert entry!=last
        return child,entry,last,reverse

    def split(self,a,b):
        """Testing hook: enumerate the child descriptions for small examples."""
        scheme = self.scheme(a,b)
        x,order,masses,_ = scheme
        unit = len(self.colour)**(len(self.free)-2)
        return x,[(t,masses[j]*unit,*self.arm(scheme,j)) for j,t in enumerate(order)]

    def lookup(self,a,b,query,mode):
        """Walk just one root-to-leaf route. No recursion limit is required.

        For ranking, the original index is offset + sign * local_rank.
        For unranking, query is always a local index. For route codes the
        test answers are independent of the orientation of a child block.
        """
        reading = mode=='unrank'
        coding = mode=='code'
        bits = []
        offset,sign = 0,1
        node = self
        n = len(node.colour)
        unit = 1
        if not coding:
            for _ in range(len(node.free)-2):
                unit *= n
        while not (len(node.free)==1 or
                   (len(node.free)==2 and len(node.exterior())<=2)):
            scheme = node.scheme(a,b)
            x,order,masses,_ = scheme
            short = query//unit if reading else None
            prefix = 0
            for j,(t,mass) in enumerate(zip(order,masses)):
                if (short < prefix+mass) if reading else (query[x]==t):
                    node,a,b,reverse = node.arm(scheme,j)
                    if reading:
                        local = query-prefix*unit
                        query = mass*unit-1-local if reverse else local
                    elif coding:
                        bits.extend(_branch_bits(j,len(order)))
                    else:
                        offset += sign*(prefix*unit+(mass*unit-1 if reverse else 0))
                        if reverse:
                            sign = -sign
                    break
                prefix += mass
            else:
                raise ValueError('invalid tree or out-of-range index')
            if not coding and unit>1:
                unit //= n
        blocks = node.terminal_blocks(a,b)
        if coding:
            for j,(block,_) in enumerate(blocks):
                if query in block:
                    bits.extend(_branch_bits(j,len(blocks)))
                    bits.extend(_branch_bits(block.index(query),len(block)))
                    return tuple(bits)
            raise ValueError('invalid tree')
        line = [f for group,rev in blocks for f in (reversed(group) if rev else group)]
        assert len(line)==node.count() and line[0]==a and line[-1]==b
        return line[query] if reading else offset+sign*line.index(query)


def _initial(n):
    if n<3:
        raise ValueError('the cyclic construction starts at n=3')
    d = _Node(tuple(range(1,n)),tuple(range(n)),tuple(range(n)))
    a = d.star(1,0)
    b = _replace(_replace(a,1,2),2,0)
    return d,a,b


def unrank(n,index):
    d,a,b = _initial(n)
    if type(index) is not int or not 0<=index<d.count():
        raise ValueError('index out of range')
    return d.lookup(a,b,index,'unrank')


def _tree_query(parent,mode):
    p = tuple(parent)
    n = len(p)
    d,a,b = _initial(n)
    if p[0]!=0 or any(type(v) is not int or not 0<=v<n for v in p):
        raise ValueError('invalid parent array')
    for u in d.free:
        for _ in range(n):
            u=p[u]
        if u!=0:
            raise ValueError('directed cycle')
    return d.lookup(a,b,p,mode)


def rank(parent):
    """Return a zero-based integer from the parent tuple of a rooted tree."""
    return _tree_query(parent,'rank')


def route(parent):
    """Probe answers in descent order. For a fixed-width suffix code,
    put the first answer at the right end and zero-pad at left to n**4.
    No full-tree index is computed.
    """
    return _tree_query(parent,'code')
