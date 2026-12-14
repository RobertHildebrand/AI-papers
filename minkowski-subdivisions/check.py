"""Exact, dependency-free examples for Sections 4 and 5. Run python3 check.py."""
from itertools import combinations
from fractions import Fraction as Q
from math import comb


def require(condition):
    if not condition:
        raise ArithmeticError("check failed")


def det(matrix):
    """Fraction-free Bareiss determinant with row pivoting."""
    a = [list(row) for row in matrix]
    n = len(a)
    prev = sign = 1
    for j in range(n - 1):
        if a[j][j] == 0:
            i = next((i for i in range(j+1,n) if a[i][j]), None)
            if i is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign = -sign
        p = a[j][j]
        for i in range(j+1,n):
            u = a[i][j]
            if not u and p == prev:
                continue
            for l in range(j+1,n):
                a[i][l], rem = divmod(a[i][l]*p-u*a[j][l],prev)
                require(rem == 0)
            a[i][j] = 0
        prev = p
    return sign*a[-1][-1] if n else 1


def normals(k, braid=True):
    eye = [tuple(int(i==j) for i in range(k)) for j in range(k)]
    if not braid:
        return eye+[(1,)*k]
    return eye+[tuple(a-b for a,b in zip(u,v)) for u,v in combinations(eye,2)]


def extension(d, r=2):
    k = len(d[0])
    return [(0,)*(k*i)+a+(0,)*(k*(r-i-1)) for i in range(r) for a in d]+[a*r for a in d]


def sweep(d, r):
    rows = extension(d,r)
    n = len(rows[0])
    # Identity rows guarantee completion of every smaller nonzero minor.
    return comb(len(rows),n), max(abs(det(a)) for a in combinations(rows,n))


class System:
    """Construct the equations in the paper using one-based indices."""
    def __init__(self):
        self.eq = []
        self.n = 0

    def fresh(self):
        self.n += 1
        return self.n

    def add(self, kind, i, j=0, rhs=0):
        self.eq.append((kind,i,j,rhs))

    def verify(self, d, padding=0):
        for _ in range(padding):
            j = self.fresh()
            self.add('x',j)
            self.add('y',j)
        k = self.n
        require(len(self.eq) == 2*k)
        rows, rhs = [], []
        for kind,i,j,b in self.eq:
            require(1 <= i <= k and 0 <= j <= k and i != j)
            v = tuple(int(h==i)-int(h==j) for h in range(1,k+1))
            zero = (0,)*k
            rows.append((zero if kind=='y' else v)+(zero if kind=='x' else v))
            rhs.append(b)
        # Independent membership check without building the entire large matrix.
        for row in rows:
            a, b = row[:k], row[k:]
            require(a==b or not any(a) or not any(b))
            v = a if any(a) else b
            require(set(v) <= {-1,0,1} and max(v.count(1),v.count(-1))==1)
        den = det(rows)
        require(abs(den)==d)
        num = det([(b,)+row[1:] for b,row in zip(rhs,rows)])
        require(Q(num,den)==Q(1,d))


def double(s, pad):
    w = System()
    last = None
    for _ in range(s):
        a,b,c = (w.fresh() for i in range(3))
        w.add('y',a)
        w.add('x',b)
        w.add('z',a,b)
        w.add('x',c,a)
        w.add('y',c,b)
        if last:
            w.add('z',last,a)
        last = c
    w.add('z',last,rhs=1)
    w.verify(2**s,pad)


def binary(d):
    w = System()
    one = last = w.fresh()
    w.add('y',one)
    steps = 0
    for bit in bin(d)[3:]:
        for j in ([last,one] if bit=='1' else [last]):
            if not steps:
                a = one
            else:
                a = w.fresh()
                w.add('y',a)
                w.add('z',a,last)
            b,c = w.fresh(), w.fresh()
            w.add('x',b)
            w.add('z',b,j)
            w.add('x',c,a)
            w.add('y',c,b)
            last = c
            steps += 1
    require(w.n == 3*steps <= 6*(d.bit_length()-1))
    w.add('z',last,rhs=1)
    w.verify(d)


def fibonacci(steps):
    w = System()
    c = w.fresh()
    w.add('y',c)
    x,y = 1,0
    for i in range(steps):
        b,n = w.fresh(),w.fresh()
        keep,change = ('x','y') if x>=y else ('y','x')
        w.add(keep,b)
        w.add('z',b,c)
        w.add(keep,n,c)
        w.add(change,n,b)
        if x >= y:
            y = x+y
        else:
            x = x+y
        c = n
    w.add('z',c,rhs=1)
    require(w.n==2*steps+1)
    f,g = 1,1
    for _ in range(steps):
        f,g = g,f+g
    require(x+y==g)
    w.verify(g)


if __name__ == '__main__':
    for k,expected in [(1,1),(2,1),(3,2)]:
        n,m = sweep(normals(k),2)
        require(m==expected)
        print(f"B_{k}, r=2: {n} maximal minors, max abs = {m}")
    for k,r in [(2,2),(2,3),(3,2)]:
        n,m = sweep(normals(k,False),r)
        require(m==1)
        print(f"D_{k}, r={r}: {n} maximal minors, max abs = {m}")
    for s in range(1,13):
        for pad in range(3):
            double(s,pad)
    print("Linked triples: every k from 3 to 38 passed.")
    for d in range(2,257):
        binary(d)
    print("Addition chains: every denominator from 2 to 256 passed.")
    for s in range(1,25):
        fibonacci(s)
    print("Fibonacci: every chain length from 1 to 24 passed.")
