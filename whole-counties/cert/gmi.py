import ctypes as c,os
from rounding import modular
from math import floor
d=c.CDLL(os.getenv('GRB_LIB','/Library/gurobi1203/macos_universal2/lib/libgurobi120.dylib'))
f=c.pythonapi.PyCapsule_GetPointer;f.restype=c.c_void_p;f.argtypes=[c.py_object,c.c_char_p]
class Vec(c.Structure):
    _fields_=[('len',c.c_int),('ind',c.POINTER(c.c_int)),('val',c.POINTER(c.c_double))]
def separate(m,M):
    v=m.getAttr('X');n=len(v);h=len(M.eq)
    upper={i for i,a in enumerate(m.getAttr('VBasis')) if a==-2}
    p=c.c_void_p(f(m._cmodel,None));ids=(c.c_int*h)()
    if d.GRBgetBasisHead(p,ids):return []
    row=Vec(0,(c.c_int*h)(),(c.c_double*h)())
    picks=[]
    for j,i in enumerate(ids):
        if not 0<=i<n or abs(v[i]-round(v[i]))<.005:continue
        if d.GRBBinvi(p,j,c.byref(row)) or not 0<row.len<=125:continue
        q=10**13
        weights=[(row.ind[t],round(row.val[t]*q)%q) for t in range(row.len) if round(row.val[t]*q)%q]
        if not weights:continue
        up=sorted({i for j,t in weights for i in M.eq[j][1] if i in upper})
        spec=[q,weights,up,1]
        b,a=modular(M,spec)
        if not a or len(a)>350:continue
        spec[-1]=max(1,max(map(abs,a.values()))//100000)
        b,a=modular(M,spec)
        gap=sum(v[i]*t for i,t in a.items())-b
        norm=(sum(t*t for t in a.values()) or 1)**.5
        if gap>1e-6*norm:picks.append((gap/norm,spec,b,a))
    return sorted(picks,reverse=True)[:24]
