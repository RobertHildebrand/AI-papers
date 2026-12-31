"""Bound propagation for necessary integer rows."""
def tighten(M):
    B=M.bounds
    from collections import deque
    rows=[(b,[(i,t) for i,t in a.items() if t]) for b,a in M.eq]
    adj=[[] for i in B]
    for j,(b,a) in enumerate(rows):
        for i,t in a:adj[i].append(j)
    def propagate(todo):
        queue=deque(todo);seen=set(todo)
        visits=0
        while queue:
            j=queue.popleft();seen.remove(j)
            b,a=rows[j]
            visits+=len(a)
            if visits>5000000:break
            free=b-sum(t*B[i][t<0] for i,t in a)
            if free<0:return False
            for i,t in a:
                l,h=B[i]
                if (h-l)*abs(t)<=free:continue
                B[i]=(l,l+free//t) if t>0 else (h-free//(-t),h)
                for k in adj[i]:
                    if k not in seen:queue.append(k);seen.add(k)
        return True
    return propagate(range(len(rows)))
