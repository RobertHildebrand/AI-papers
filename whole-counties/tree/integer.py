"""Tiny Illinois proof. Indices refer to ascending county FIPS."""
import csv,json
F,P,E=json.load(open('reference.json'))['IL']
r=next(x for x in csv.DictReader(open('Results.csv')) if x['case']=='IL_CD')
L,U,S=map(int,[r['L'],r['U'],r['divided']])
assert S==2
a,b,c,d,e=[F.index(x) for x in ['17031','17043','17097','17197','17063']]
assert {i for i,p in enumerate(P) if p>U}=={a,b}
def total(A):return sum(P[i] for i in A)
def border(A):return {i for edge in E if A.intersection(edge) for i in edge}-A
assert P[c]<L and all(P[c]+P[i]>U for i in border({c})-{a})
assert {i for i in border({d})-{a,b} if P[d]+P[i]<=U}=={e}
assert P[d]+P[e]<L and all(P[d]+P[e]+P[i]>U for i in border({d,e})-{a,b})
assert total({a,b,c,d})>10*U
# A nine-split plan has exactly eleven distinct contacts, no overlap.
assert 7*U<P[a]+P[c]<8*L
assert all(P[a]+P[c]+P[i]>8*U for i in border({a,c})-{b})
assert P[b]+P[d]>2*U
# In Cook's nine districts, Will can bring only Grundy along.
assert all(total({a,c,d})+P[i]>9*U for i in border({a,c})-{b,d})
assert total({a,c,d,e})<9*L
print('Illinois Congress requires at least 10 splits.')
