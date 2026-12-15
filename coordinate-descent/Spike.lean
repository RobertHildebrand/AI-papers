import Std
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

def M : Nat := 1000000000000
def lowerPower (x y n : Nat) := M*x^n / y^n

-- v = 0 denotes an unbounded interval in S.
def box (l h u v : Nat) : Bool :=
  let r := max (lowerPower 35 36 36) (lowerPower (35*M+l) (36*M) 72)
  let k := v/h
  let t := v%h
  let D := if v == 0 then 0 else (M-h)^k*(M-t)/M^k
  let F := if v == 0 then 0 else
    (M-h)^(k-1)*(M*(M-h)+k*h*(M-t))/M^k
  let e := if v == 0 then 0 else lowerPower (100*M-v) (100*M) 100
  let B := ((M-r)*(M-F)+r-1)/r
  let y := u-h
  decide (l ≤ h ∧ h ≤ M ∧ h > 0 ∧ u > M+h ∧
    (v = 0 ∨ (u ≤ v ∧ v ≤ 4*M)) ∧
    4*r*M*u + 2*B*D*u > h*M*u+2*B*(M-e)*M ∧
    r*(2*M-h)>h*M ∧
    r*(2*M-h)*y*y+2*(M-h)*l*(y-M)*M >
      h*M*y*y+B*(M-l)^2*y)

def cover : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, l,h,u,v => box l h u v
  | fuel+1,l,h,u,v =>
    if box l h u v then true
    else if v == 0 || 4*(h-l) >= v-u then
      cover fuel l ((l+h)/2) u v && cover fuel ((l+h)/2) h u v
    else
      cover fuel l h u ((u+v)/2) && cover fuel l h ((u+v)/2) v

theorem middle : cover 32 0 (3*M/5) (3*M) (4*M) = true := by decide +kernel
theorem edge : cover 32 (27*M/50) (3*M/5) (14*M/5) (3*M) = true := by decide +kernel
theorem tail : cover 32 0 (3*M/5) (4*M) 0 = true := by decide +kernel
#print axioms middle
#print axioms edge
#print axioms tail
