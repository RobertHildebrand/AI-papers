"""Exact checks for Section 3.1, using Python 3 and no external packages."""
from itertools import combinations

def power(j,v):
    sign = 1 if j >= 0 else -1
    x,y = v
    for _ in range(abs(j)):
        x,y = 3*x+sign*4*y, sign*2*x+3*y
    return x,y

def det(v,w):
    return v[0]*w[1]-v[1]*w[0]

def chain(points):
    result = []
    for u in points:
        while len(result)>=2:
            x,y=result[-2]
            a,b=result[-1]
            if det((a-x,b-y),(u[0]-x,u[1]-y))>0:
                break
            result.pop()
        result.append(u)
    return result[:-1]

def check(k):
    a,b,c=power(-k,(3,1)),power(k,(3,1)),power(-k,(1,0))
    assert det(a,c)==-1
    # Inverse coordinates r=det(x-by,c)/det(a,c), s=y, t=det(a,x-by)/det(a,c).
    r=(-c[1],c[0],det(b,c))
    s=(0,0,1)
    t=(a[1],-a[0],det(a,b))
    rows=[r,tuple(-i for i in r),s,tuple(-i for i in s),t,tuple(-2*i for i in t)]
    def minor(x,y,z):
        return x[0]*det(y[1:],z[1:])-y[0]*det(x[1:],z[1:])+z[0]*det(x[1:],y[1:])
    assert max(abs(minor(*triple)) for triple in combinations(rows,3))==2
    delta=max(abs(row[-1]) for row in rows)
    # Enumerate doubled z in the odd/even coset. For each first coordinate
    # only the vertical endpoints can be vertices. Intersect both pairs
    # of determinant inequalities with the vertical line at i.
    points=[]
    count=0
    width=2*det(a,b)
    for i in range(1,2*(a[0]+b[0])+1,2):
        lo=max(-((width-i*b[1])//(2*b[0])), -((-i*a[1])//(2*a[0])))
        hi=min((i*b[1])//(2*b[0]), (width+i*a[1])//(2*a[0]))
        if lo<=hi:
            count+=hi-lo+1
            points.append((i,2*lo))
            if lo<hi:
                points.append((i,2*hi))
    vertices=set(chain(points)+chain(reversed(points)))
    witnesses={power(j,(1,0)) for j in range(-k+1,k)}
    assert len(witnesses)==2*k-1 and witnesses<=vertices
    print(k,delta,count,len(vertices),len(witnesses))

if __name__=='__main__':
    print('K delta feasible_on_face face_hull_vertices certified_subset')
    for k in range(2,8):
        check(k)
