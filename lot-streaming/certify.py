from csv import DictReader,writer
from fractions import Fraction as F
from math import lcm
from check import check
header="""import Search
namespace Grid
open Lot
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
def Optimal (P : Data) (m U N B : Nat) := Feasible P m U N B ∧
  ∀ i, i < B → ¬ Feasible P m U N i
theorem cert (P : Data) (m U N B : Nat)
    (yes : test P m U N B = true) (no : test P m U N (B-1) = false) :
    Optimal P m U N B := by
  refine ⟨(correct P m U N B).mp yes,?_⟩
  intro i hi f
  have e := (correct P m U N (B-1)).mpr (monotone P f (by omega))
  rw [no] at e
  contradiction
"""
out=open('lean/Grid.lean','w');print(header,file=out)
csv=open('uncapped.csv','w');w=writer(csv);w.writerow('U t m p optimum count sizes machines'.split())
for idx,r in enumerate(DictReader(open('grid.csv'))):
 U,m=int(r['U']),int(r['m'])
 t,p=map(F,(r['t'],r['p']))
 D=lcm(t.denominator,p.denominator)
 for N in (U//2,U):
  M,s,j=check(U,m,p,t,N)
  if N==U:w.writerow([U,t,m,p,M,len(s),s,j])
  else:assert M==F(r['optimum'])
  assert ((M-U)*D).denominator==1
  args=f'⟨{p*D},{t*D},{D},by decide,by decide⟩ {m-1} {U} {N} {(M-U)*D}'
  name=f'grid{idx}_{N}'
  print(f'theorem {name} : Optimal {args} :=\n  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)\n#print axioms {name}',file=out)
print('end Grid',file=out)
