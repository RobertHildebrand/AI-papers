"""Alternate exact-cover test, taking the district count, not slack, as a resource."""
from pathlib import Path
import sys,time
def cover(rows,W,L,K):
    from bisect import bisect_right
    n=len(W)
    rows=sorted(rows,key=lambda t:t[1]); costs=[t[1] for t in rows]
    by=[0]*n
    valid=[0]*(K+1)
    cols=[]
    for k,(bits,w) in enumerate(rows):
        a=bits
        pop=0
        while a:
            b=a&-a
            i=b.bit_length()-1
            pop+=W[i]
            by[i]|=1<<k
            a-=b
        q,r=divmod(pop-w,L)
        assert not r and 1<=q<=K
        valid[q]|=1<<k
        cols.append((bits,q))
    for k in range(1,len(valid)):valid[k]|=valid[k-1]
    order=sorted(range(n),key=lambda i:by[i].bit_count())
    failed=set()
    def search(rem,k,allowed,slack):
        if not rem:return k==0
        if not k or (rem,k) in failed:return False
        eligible=allowed&valid[k]&((1<<bisect_right(costs,slack))-1)
        count=len(rows)+1
        for i in order:
            if (rem>>i)&1:
                hit=by[i]&eligible
                if hit.bit_count()<count:
                    count=hit.bit_count()
                    options=hit
                if count<=1 or by[i].bit_count()>1200:break
        while options:
            low=options&-options
            v,q=cols[low.bit_length()-1]
            options-=low
            a=v;deny=0
            while a:
                b=a&-a
                deny|=by[b.bit_length()-1]
                a-=b
            if search(rem^v,k-q,eligible&~deny,slack-costs[low.bit_length()-1]):return True
        failed.add((rem,k))
        return False
    ans=search((1<<n)-1,K,valid[K],sum(W)-K*L)
    return ans,len(failed)
