"""Discard rows that leave no disjoint row for some other whole county."""
def filter_rows(rows,D):
    bucket={}
    masks=[]
    for j,(S,p,r) in enumerate(rows):
        W=set(S)-D
        masks.append(W)
        for i in W:bucket[i]=bucket.get(i,0)|(1<<j)
    order=sorted(bucket,key=lambda i:bucket[i].bit_count())
    active=(1<<len(rows))-1
    while True:
        old=active
        for j,W in enumerate(masks):
            if not W or not (active>>j)&1:continue
            rest=active
            for i in W:rest &= ~bucket[i]
            if any(i not in W and not(rest&bucket[i]) for i in order):
                active^=1<<j
        if active==old:return [r for j,r in enumerate(rows) if active>>j&1]
