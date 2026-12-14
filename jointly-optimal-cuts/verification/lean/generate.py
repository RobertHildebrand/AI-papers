"""Emit Lean proof obligations from saved certificates; Lean checks the output."""
from pathlib import Path
from fractions import Fraction
import json,sys
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'computations'))
from uniform_pair_certificate import base_packing
out=['import JointCuts\n\nnamespace JointCuts\n']
out.append('''def coefficient (q : Nat) (x : Nat → Rat) (i : Nat) : Rat :=
  if i = 0 then 0 else if i = q-1 then 1 else
  if 2*i = q-1 then 1/2 else
  if i < (q-1)/2 then x i else 1-x (q-1-i)
''')
def rat(v):
 v=Fraction(v);return f'({v.numerator} / {v.denominator} : Rat)'
certs=json.loads((root/'results/middle-prefix-certificate-q17.json').read_text())['certificates'][:3]
for c in certs:
 k=c['k'];target=' + '.join(f'coefficient 17 x {j}' for j in range(2,k+2))
 out.append(f'''\ntheorem prefix_q17_{k} (x : Nat → Rat)
    (hsub : ∀ i j : Nat, i+j < 17 →
      0 ≤ coefficient 17 x i + coefficient 17 x j - coefficient 17 x (i+j)) :
    {rat(Fraction(k*(k+3),32))} ≤ {target} := by
''')
 terms=[]
 for idx,t in enumerate(c['terms']):
  i,j=t['inputs'];r=f'(coefficient 17 x {i} + coefficient 17 x {j} - coefficient 17 x {i+j})'
  out.append(f'  have h{idx} := Rat.mul_nonneg (show 0 ≤ {rat(t["weight"])} from by grind) (hsub {i} {j} (by decide))\n')
  terms.append(f'{rat(t["weight"])} * {r}')
 expr='0';proof='(show (0 : Rat) ≤ 0 from Rat.le_refl)'
 for idx in reversed(range(len(terms))):
  expr=terms[idx]+' + ('+expr+')';proof=f'(Rat.add_nonneg h{idx} {proof})'
 out.append(f'  have htotal : 0 ≤ {expr} := {proof}\n')
 out.append('  simp [coefficient] at htotal ⊢\n  grind\n')
out.append('''
def weightedCount (patterns : List (List Nat × Rat)) (j : Nat) : Rat :=
  (patterns.map (fun p => p.2 * (p.1.count j : Rat))).foldr (· + ·) 0

def packingValid (capacity L : Nat) (patterns : List (List Nat × Rat)) : Prop :=
  (∀ p ∈ patterns, p.1.sum = capacity ∧ 0 < p.2 ∧
    ∀ j ∈ p.1, 2 ≤ j ∧ j ≤ L) ∧
  (∀ j : Fin (L-1), weightedCount patterns (j.val+2) = 1)

''')
for capacity in (12,14):
 for L in range(2,11):
  pats=base_packing(capacity,L)
  val='['+', '.join('(['+', '.join(map(str,p))+'], '+rat(w)+')' for p,w in pats)+']'
  out.append(f'def packing_{capacity}_{L} : List (List Nat × Rat) := {val}\n')
  cases=' ∨ '.join(f'j.val = {i}' for i in range(L-1))
  out.append(f'theorem packing_{capacity}_{L}_valid : packingValid {capacity} {L} packing_{capacity}_{L} := by\n  constructor\n  · simp [packing_{capacity}_{L}] <;> grind\n  · intro j\n    have h : {cases} := by omega\n')
  if L>2:out.append('    rcases h with '+' | '.join('h' for _ in range(L-1))+'\n')
  out.append(f'    all_goals simp [h, weightedCount, packing_{capacity}_{L}] <;> grind\n')
out.append('\n#print axioms linear_certificate\n')
for k in range(1,4):out.append(f'#print axioms prefix_q17_{k}\n')
for c in (12,14):
 for L in range(2,11):out.append(f'#print axioms packing_{c}_{L}_valid\n')
out.append('end JointCuts\n')
(root/'verification/lean/Certificates.lean').write_text(''.join(out))
