import numpy as np
def dot(u,v):return (u*v).sum(-1)
def norm(v):return np.sqrt(dot(v,v))
def point(x,u,v):
    a=np.clip(dot(x-u,v-u)/dot(v-u,v-u),0,1)
    return norm(x-u-a[:,None]*(v-u))
def gap(a,b,c,d):
    e=b-a;f=d-c;g=a-c
    u=dot(e,e);v=dot(e,f);w=dot(f,f);h=dot(e,g);k=dot(f,g)
    den=u*w-v*v
    with np.errstate(invalid='ignore',divide='ignore'):
        s=(v*k-w*h)/den;q=(u*k-v*h)/den
        dist=np.where((s>=0)&(s<=1)&(q>=0)&(q<=1),norm(g+s[:,None]*e-q[:,None]*f),np.inf)
    return min(z.min() for z in (dist,point(a,c,d),point(b,c,d),point(c,a,b),point(d,a,b)))
