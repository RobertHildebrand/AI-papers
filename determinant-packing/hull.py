"""Exact integer hulls of rational polyhedra. Requires libisl."""
import ctypes as C
from ctypes.util import find_library
from fractions import Fraction
from math import lcm
import json, sys, os

lib = C.CDLL(os.getenv("ISL_LIBRARY") or find_library("isl") or "libisl.so")
P, I = C.c_void_p, C.c_int
callback = C.CFUNCTYPE(I, P, P)

def bind(name, result, *args):
    fn = getattr(lib, "isl_" + name)
    fn.restype, fn.argtypes = result, args
    return fn

allocate = bind("ctx_alloc", P)
release = bind("ctx_free", None, P)
read = bind("set_read_from_str", P, P, C.c_char_p)
empty = bind("set_is_empty", I, P)
bounded = bind("set_is_bounded", I, P)
scan = bind("set_foreach_point", I, P, callback, P)
coord = bind("point_get_coordinate_val", P, P, I, I)
string = bind("val_to_str", P, P)
free_set = bind("set_free", P, P)
free_val = bind("val_free", P, P)
free_point = bind("point_free", P, P)
free = C.CDLL(None).free
free.argtypes, free.restype = [P], None

def checked(p):
    if not p:
        raise RuntimeError("libisl failure")
    return p

def points(ctx, names, conditions, existence_only=False):
    expression = "{ [" + ",".join(names) + "] : " + " and ".join(conditions) + " }"
    region = checked(read(ctx, expression.encode()))
    result, errors = [], []
    @callback
    def collect(pt, _):
        try:
            row = []
            for j in range(len(names)):
                value = checked(coord(pt, 3, j))  # isl_dim_set
                try:
                    buf = checked(string(value))
                    try:
                        row.append(int(C.string_at(buf)))
                    finally:
                        free(buf)
                finally:
                    free_val(value)
            result.append(tuple(row))
            return 0
        except BaseException as exc:
            errors.append(exc)
            return -1
        finally:
            free_point(pt)
    try:
        if existence_only:
            status = empty(region)
            if status < 0:
                raise RuntimeError("emptiness check failed")
            return status == 0
        if bounded(region) != 1:
            raise ValueError("unbounded enumeration region")
        status = scan(region, collect, None)
        if errors:
            raise errors[0]
        if status < 0:
            raise RuntimeError("scan failed")
        return sorted(set(result))
    finally:
        free_set(region)

def normalize(row):
    if any(type(v) not in (str,int) for v in row):
        raise ValueError("use integers or rational strings")
    vals = list(map(Fraction, row))
    scale = lcm(*(t.denominator for t in vals))
    return [int(scale*t) for t in vals]

def split(A):
    """Euclidean column operations yield A*T = [B,0] with T unimodular."""
    n = len(A[0])
    T = [[int(i==j) for j in range(n)] for i in range(n)]
    B = [a[:] for a in A]
    k = 0
    for row in B:
        if not any(row[k:]):
            continue
        for j in range(k+1,n):
            while row[j]:
                q = row[k]//row[j]
                for a in B+T:
                    a[k],a[j] = a[j],a[k]-q*a[j]
        k += 1
    return [a[:k] for a in B], [a[:k] for a in T], list(zip(*(a[k:] for a in T)))

def form(a,names):
    return "0" + "".join(f" {v:+d}*{x}" for v,x in zip(a,names) if v)

def hull(A,b,method="project"):
    """Return vertices, irreducibles, and homogeneous recession inequalities."""
    if not A or len(A)!=len(b) or not A[0] or any(len(a)!=len(A[0]) for a in A):
        raise ValueError("expected rectangular nonempty A and matching b")
    rows = [normalize([*a,t]) for a,t in zip(A,b)]
    A,b = [r[:-1] for r in rows], [r[-1] for r in rows]
    n = len(A[0])
    B,T,lines = split(A)
    if lines:
        if B[0]:
            base = hull(B,b,method)["vertices"]
            lifts = [tuple(sum(a*z for a,z in zip(row,y)) for row in T) for y in base]
        else:
            lifts = [(0,)*n] if min(b)>=0 else []
        return dict(empty=not lifts,vertices=[],irreducibles=[],generators=lifts,
                    lineality_basis=lines if lifts else [],recession_A=A if lifts else None)
    x,u,w = [[f"{s}{i}" for i in range(k)] for s,k in [('x',n),('u',n),('w',len(A))]]
    feasible = [form(a,x)+f" <= {t}" for a,t in zip(A,b)]
    nz = "("+" or ".join(f"{v} != 0" for v in u)+")"
    ctx = checked(allocate())
    try:
        if method=="project":
            # Integral symmetric steps are quantified before enumeration.
            tests = [form(a,x)+" + ("+form([sign*v for v in a],u)+f") <= {t}"
                     for a,t in zip(A,b) for sign in (-1,1)]
            exclude = "not (exists "+",".join(u)+" : "+" and ".join([nz]+tests)+")"
            X = points(ctx,x,feasible+[exclude])
        elif method=="scan":
            X = []
            for p in points(ctx,x,feasible):
                tests = [form([sign*v for v in a],u)+f" <= {t-sum(v*z for v,z in zip(a,p))}"
                         for a,t in zip(A,b) for sign in (-1,1)]
                if not points(ctx,u,[nz]+tests,True):
                    X.append(p)
        else:
            raise ValueError("expected project or scan")
        vertices = []
        for p in X:
            tests = [f"{v} >= 1" for v in w]
            for q in X:
                if p!=q:
                    coeff = [sum(v*(s-t) for v,s,t in zip(a,p,q)) for a in A]
                    tests.append(form(coeff,w)+" >= 1")
            if points(ctx,w,tests,True):
                vertices.append(p)
        return dict(empty=not X, vertices=vertices, irreducibles=X,
                    recession_A=A if X else None)
    finally:
        release(ctx)

if __name__=="__main__":
    print(json.dumps(hull(**json.load(sys.stdin)),indent=2))
