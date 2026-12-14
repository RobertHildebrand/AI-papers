"""Python 3.8+, standard library. Exact verification in dimensions 7 through 10."""
from itertools import combinations, permutations, product
from pathlib import Path
import json

def require(test):
    if not test:
        raise ValueError("certificate failed")

def dot(x,w):
    return sum(a*b for a,b in zip(x,w))

def add(*args):
    return tuple(map(sum,zip(*args)))

def neg(x):
    return tuple(-a for a in x)

def sub(x,y):
    return add(x,neg(y))

def double(x):
    return add(x,x)

ORDER = '20040255423343133122433143541231320212045040115201322021'
def generate(k):
    I,J=range(8),range(8,k)
    X=[tuple(int(i==j)+int(i==7)*h for j,h in
             zip([*range(6),*J],[1,1,1,1,-1,-1]+[0]*len(J))) for i in range(k)]
    V=[add(X[i],X[j],neg(X[l])) for i,j in combinations(range(k),2)
       for l in range(k) if l not in (i,j)]
    V.extend(sub(double(X[(i+1)%k]),X[i]) for i in range(k))
    exceptions={1:2,4:1,32:2,33:3}
    Y=[]
    for t,s in enumerate(combinations(range(1,8),3)):
        T=(0,)+s
        if t in exceptions:
            T=sorted(set(I)-set(T))
        Y.append(add(*(X[i] if j in (0,exceptions.get(t,1))
                       else neg(X[i]) for j,i in enumerate(T))))
    for c in J:
        for y in Y:
            V.extend([add(X[c],y),sub(X[c],y)])
    for t in range(2,len(J)+1):
        for T in combinations(J,t):
            z=add(*(neg(X[i]) if a%2 else X[i] for a,i in enumerate(T)))
            if t%2==0:
                for s,o in zip(combinations(I,3),ORDER):
                    i,j,l=list(permutations(s))[int(o)]
                    V.extend([add(X[i],X[j],neg(X[l]),neg(z)),
                              add(X[i],neg(X[j]),X[l],z)])
                if t>2:
                    for i in I:
                        V.extend([add(X[i],z),sub(X[i],z)])
            else:
                for y in Y+[sub(X[i],X[j]) for i,j in combinations(I,2)]:
                    w=dot(y[:6],(128,64,32,16,8,4))
                    p=add(z,neg(y) if w<0 else y)
                    V.extend([p,sub(double(X[T[0]]),p)])
                if t>3:
                    V.extend([z,sub(double(X[T[0]]),z)])
    return X,V

def verify(k):
    X,V=generate(k)
    known=set(V+X)
    require(len(V)==2**(k-1)-k+k*(k-1)*(k-2)//6 and len(known)==len(V)+k)
    vertices=set(V)
    for x in X:
        require(any(sub(double(x),v) in vertices for v in V))
    W=json.loads(Path(__file__).with_name('cert%d.json'%k).read_text())
    cuts,exposed=[],set()
    for w in W:
        require(len(w)==k-2 and all(type(a) is int for a in w))
        scores=[dot(v,w) for v in V]
        b=max(scores)
        cuts.append((w,b))
        if scores.count(b)==1:
            exposed.add(V[scores.index(b)])
    require(exposed==vertices)
    box=[range(min(col),max(col)+1) for col in zip(*V)]
    count=0
    for x in product(*box):
        count+=1
        if x not in known:
            require(any(dot(x,w)>b for w,b in cuts))
    print('Verified',len(exposed),'vertices,',len(X),'nonvertices,',count,'box points.',flush=True)

if __name__=='__main__':
    for k in (9,10,11,12):
        verify(k)
