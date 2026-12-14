import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/- Scalar checks for pair-transfer.tex. No graph objects or interval search
   are formalized in this file. All graphs and role hypotheses are external.
   Tested with Lean 4.34.0-rc2 and Mathlib. -/
namespace PairTransfer

theorem link {e o q b c t d : ℝ}
    (hedge : 415/2*(e-o)-704/5*(1-o+b) ≤ c+t)
    (hdef : 415/2*(d-o) = t+704/5*(1-q-o)) :
    415/2*(e-d)-704/5*(q+b) ≤ c := by linarith

theorem branch {s g q t : ℝ}
    (hg : 0 ≤ g) (hq : q ≤ s) (hpack : 2-q-g ≤ t*s)
    (hpos : 704/5 < 415/2*(1-s-g)) (hs : 0 ≤ s) :
    5 < t ∧ g < 13/40 := by
  constructor
  · by_contra! h
    linarith [mul_le_mul_of_nonneg_right h hs]
  · linarith


open Finset
open scoped BigOperators

/-- The covering inequality for a singleton pays the more negative charge.
    The assumptions are the canonical shortfall, nonnegative loss. -/
theorem singleton {loss defic back raw : ℝ} (hl : 0 ≤ loss) 
    (hs : 2-back ≤ loss+defic) :
    0 ≤ max raw (-(196/5)*(2-back)) + 48*loss + (196/5)*defic := by
  linarith only [hl, hs, le_max_right raw (-(196/5)*(2-back))]

theorem floorOrder {back raw : ℝ} (hb : back ≤ 2) :
    max raw (-(196/5)*(2-back)) ≤ max raw (-(124/5)*(2-back)) := by
  exact max_le_max le_rfl (by linarith)

/-- If the projected group fits into two unit parts, the smaller part
    has at most k of the 2k+1 entries. The counting input is explicit. -/
theorem targetMark {a b s k N : ℝ} (hm : a+b=2-s)
    (hl : a ≤ 1) (hr : b ≤ 1) (hp : a ≤ k*N ∨ b ≤ k*N) :
    1-s ≤ k*N := by rcases hp with h | h <;> linarith

/-- An arbitrary family of component inequalities. T is the sum of the
    selected-pair reductions drawn from each component. All other terms
    (including the 48 loss term) are in right. -/
theorem componentSum {ι : Type} (components : Finset ι)
    (left right T deficit : ι → ℝ) (delta : ℝ)
    (h : ∀ i ∈ components, left i ≤ right i + (196/5)*deficit i - T i)
    (hd : ∑ i ∈ components, deficit i ≤ delta) :
    ∑ i ∈ components, left i ≤
      (∑ i ∈ components, right i) + (124/5)*delta + (72/5)*delta -
      ∑ i ∈ components, T i := by
  have hsum := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith

/-- Finite-set transfer. 'cost' is the local left side, 'base' the original
    allowance. 'extra' is the additional count of marked targets. -/
theorem transfer {ι : Type} (pairs : Finset ι)
    (cost base weight extra rebate : ι → ℝ) {W K : ℝ}
    (h : ∀ i ∈ pairs, cost i - rebate i + (2/27)*weight i ≤ base i + 2*extra i)
    (hw : W ≤ K + (∑ i ∈ pairs, cost i) - ∑ i ∈ pairs, rebate i) :
    W ≤ K + (∑ i ∈ pairs, base i) + 2*(∑ i ∈ pairs, extra i) -
      (2/27)*(∑ i ∈ pairs, weight i) := by
  have hsum := Finset.sum_le_sum h
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  linarith

/-- Distinct stars in the marked set have distinct centers. The main-star
    condition is expressed by the degree mass bounds in this lemma. -/
theorem distinctCenters {w v eta : ℝ} (he : 0 ≤ eta)
    (hw : 1+eta < w) (hv : 1+eta < v) (h : w+v ≤ 2+eta) : False := by
  linarith

theorem large {s g t r : ℝ}
    (ht : 60 ≤ t) (hr : 1 ≤ r) (hs : 0 ≤ s) (hg : 0 ≤ g) :
    (1+2/27)*(415/2*(1-s-g)-704/5)+24*g+56+56 ≤ 4*(t+r) := by
  linarith

theorem leaf {v F g : ℝ} (hv : 0 < v) (hg : 0 ≤ g)
    (htent : v*(F+84*g) ≤ 667/10*v-415) :
    F+84*g+61/5+(2/27)*F ≤ 4*v := by
  apply le_of_mul_le_mul_left _ hv
  nlinarith only [htent, hv, mul_nonneg hv.le hg, sq_nonneg (4*v-22637/540)]



theorem node {k j b t s e o : ℝ}
    (hk : 3 ≤ k) (hj : j = 0 ∨ j = 1 ∨ 2 ≤ j)
    (hb : b ≤ k-2) (hb3 : j = 0 → k < 4 → b = 0)
    (hzero : j = 0 → e = 0)
    (hmark : b = t+s) (hs : 0 ≤ s) (hsj : s ≤ j)
    (hmass : e ≤ 2*(k-j)-t-2*j)
    (hspecial : j = 1 → 0 < s → e ≤ 1+o) (ho : 0 ≤ o) :
    e ≤ 2*(k-3) + 2*j - b + o := by
  rcases hj with hj|hj|hj
  · by_cases h : k < 4
    · linarith [hb3 hj h,hzero hj]
    · linarith [hzero hj]
  · by_cases h : 0 < s
    · linarith [hspecial hj h]
    · linarith
  · linarith

theorem rank {n m D H b o L : ℝ}
    (hrank : m ≤ 2*n-3-D-H) (hsum : 2*(L-n) ≤ 2*D+2*H-b+o) :
    2*(m-n+1)+b+2*(L-n)-o+4 ≤ 2*n := by linarith

theorem block {n m b L o g a tour H : ℝ}
    (hrank : 2*(m-n+1)+b+2*(L-n)-o+4 ≤ 2*n)
    (hglobal : g ≤ 415/2-4+1276/5*(L-n)-12*o+4*(m-n+1)+2*b-(2/27)*H)
    (hrestore : a ≤ g-415/2+415*(L-n))
    (hphysical : (10481/30)*tour ≤
      (4*(10481/30)/3+(704/5)/9)*n + (704/5)*(L-n)/3 -
      2*(415/2+704/5+2*24)/3+(2/3)*a) :
    10481*tour ≤ 14524*L-8166+208*(L-n)-200*o-(40/27)*H := by linarith

theorem signed {n L tour H : ℝ}
    (hsum : tour ≤ n+(n-2)*(1-2816/9041)/3+(2816/9041)*(L-2)/2+
      2*(415/2)/(9041/20)*(L-n)+H/(9041/20)) :
    9041*tour ≤ 12524*L-2816*(L-n)-6966+20*H := by linarith


theorem combined {n L tour H o : ℝ} (ho : 0 ≤ o)
    (hthree : 10481*tour ≤ 14524*L-8166+208*(L-n)-200*o-(40/27)*H)
    (htwo : 9041*tour ≤ 12524*L-2816*(L-n)-6966+20*H) :
    301069*tour ≤ 417196*L-16*(L-n)-234414 := by linarith

theorem glued {n L tour p : ℝ} (hp : 2 ≤ p)
    (hsum : 301069*tour ≤ 417196*L-16*(L-(n+p-1))-232254*p) :
    301069*tour ≤ 417196*L-16*(L-n)-234414 := by linarith

theorem bridge : (301069:ℝ)*2 = 417196*2-232254 := by norm_num

theorem ratio : (417196:ℝ)/301069 < 29060524/20971041 ∧
    29060524/20971041 < (14524:ℝ)/10481 := by norm_num

#print axioms link
#print axioms branch
#print axioms singleton
#print axioms floorOrder
#print axioms targetMark
#print axioms componentSum
#print axioms transfer
#print axioms distinctCenters
#print axioms large
#print axioms leaf
#print axioms node
#print axioms rank
#print axioms block
#print axioms signed
#print axioms combined
#print axioms glued
#print axioms bridge
#print axioms ratio
end PairTransfer
