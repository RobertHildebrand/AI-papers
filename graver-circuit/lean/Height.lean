import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! An arithmetic height argument for a conformal circuit decomposition. -/
namespace SharpRow.Height
open Finset
private theorem carryStep (m a j : ℕ) (ha : a<m) :
    (if a < ((j+1)*a)%m then 1 else 0) + ((j+1)*a)/m +
       (if j=0 then 1 else 0) ≤ 1+(j*a)/m := by
  by_cases h : j=0
  · simp [h,Nat.mod_eq_of_lt ha,Nat.div_eq_of_lt ha]
  simp only [if_neg h,add_zero]
  have H := Nat.div_add_mod (j*a) m
  have H' := Nat.div_add_mod ((j+1)*a) m
  have hm : 0<m := by omega
  have b := Nat.mod_lt (j*a) hm
  have b' := Nat.mod_lt ((j+1)*a) hm
  have hmul : (j+1)*a = j*a+a := by ring
  by_cases hc : ((j+1)*a)/m ≤ (j*a)/m
  · split <;> omega
  · have L := Nat.mul_le_mul_left m (show (j*a)/m+1 ≤ ((j+1)*a)/m by omega)
    have hi : ((j+1)*a)/m ≤ (j*a)/m+1 := by
      by_contra! hn
      have := Nat.mul_le_mul_left m (show (j*a)/m+2 ≤ ((j+1)*a)/m by omega)
      rw [Nat.mul_add,Nat.mul_two] at this
      omega
    have small : ((j+1)*a)%m ≤ a := by nlinarith
    simp only [if_neg (Nat.not_lt_of_ge small),zero_add]; omega

private theorem carrySum (m a h : ℕ) (ha : a<m) :
    (∑ j ∈ range h, if a < ((j+1)*a)%m then 1 else 0) + (h*a)/m +
      (if h=0 then 0 else 1) ≤ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have H := carryStep m a h ha
    rw [sum_range_succ]
    by_cases hz : h=0 <;> simp [hz] at H ih ⊢ <;> omega

theorem heightCount {m l : ℕ} (a : Fin l → ℕ) (hm : 1<m) (ha : ∀ i, a i<m)
    (hit : ∀ t, 1<t → t<m → ∃ i, a i < (t*a i)%m) :
    (m-2) + (∑ i, a i) + l ≤ l*m := by
  let bad (i : Fin l) (j : ℕ) := if a i < ((j+1)*a i)%m then 1 else 0
  have each (i : Fin l) : (∑ j ∈ range m, bad i j)+a i+1 ≤ m := by
    simpa [bad,Nat.ne_of_gt (show 0<m by omega),Nat.mul_div_cancel_left _ (show 0<m by omega)]
      using carrySum m (a i) m (ha i)
  have hsum := sum_le_sum (s := univ) (fun i _ => each i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  rw [sum_comm] at hsum
  have one (j : ℕ) (hj : j ∈ range (m-2)) : 1 ≤ ∑ i, bad i (j+1) := by
    obtain ⟨i,hi⟩ := hit (j+1+1) (by omega) (by have := mem_range.mp hj; omega)
    exact (show 1=bad i (j+1) by simp [bad,hi]).le.trans (single_le_sum (f := fun k => bad k (j+1)) (fun _ _ => Nat.zero_le _) (mem_univ i))
  have low := sum_le_sum (s := range (m-2)) one
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at low
  have hshift := sum_range_succ' (fun j => ∑ i, bad i j) (m-2)
  have hlast := sum_range_succ (fun j => ∑ i, bad i j) (m-2+1)
  have hh : m-2+1+1=m := by omega
  rw [hh] at hlast
  simp only [Nat.cast_id] at low hsum
  omega

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def norm (x : ι → ℕ) := ∑ j, x j
def legal (row : ι → ℤ) (x : ι → ℕ) := ∑ j, row j * (x j : ℤ) = 0
def primitive (row : ι → ℤ) (x : ι → ℕ) := legal row x ∧ x ≠ 0 ∧
  ∀ y, legal row y → (∀ j, y j ≤ x j) → y=0 ∨ y=x

def rep {l : ℕ} (x : ι → ℕ) (ray : Fin l → ι → ℕ) (m : ℕ) :=
  0<m ∧ ∃ a : Fin l → ℕ, ∀ j, m*x j = ∑ i, a i * ray i j

omit [DecidableEq ι] in
theorem height_from_rays {row : ι → ℤ} {x : ι → ℕ} (hx : primitive row x)
    {l C : ℕ} (ray : Fin l → ι → ℕ) (rlegal : ∀ i, legal row (ray i))
    (nonzero : ∀ i, ray i ≠ 0) (bounded : ∀ i, norm (ray i) ≤ C)
    (ex : ∃ m, rep x ray m) (long : C < norm x) :
    ∃ m, 0<m ∧ (m-2) + l ≤ l*m ∧
      m*norm x + ((m-2)+l)*C ≤ l*m*C := by
  classical
  let m := Nat.find ex
  obtain ⟨hm,a,eqn⟩ : rep x ray m := Nat.find_spec ex
  have ha (i : Fin l) : a i<m := by
    by_contra! hi
    have le (j : ι) : ray i j ≤ x j := by
      have h := (Nat.mul_le_mul_right (ray i j) hi).trans
        (single_le_sum (fun k _ => Nat.zero_le (a k*ray k j)) (mem_univ i))
      rw [← eqn j] at h
      exact Nat.le_of_mul_le_mul_left h hm
    rcases hx.2.2 (ray i) (rlegal i) le with h | h
    · exact nonzero i h
    · have h' := bounded i; rw [h] at h'; omega
  have big : 1<m := by
    by_contra! h
    have az (i) : a i=0 := by have := ha i; omega
    have xz : x=0 := by funext j; have h' := eqn j; simpa [az,show m=1 by omega] using h'
    exact hx.2.1 xz
  have hit (t : ℕ) (ht : 1<t) (ht' : t<m) : ∃ i, a i < (t*a i)%m := by
    by_contra! no
    let q (i : Fin l) := t*a i / m
    let b (i : Fin l) := t*a i % m
    let w (j : ι) := ∑ i, q i * ray i j
    have splitEq (j : ι) : m*(t*x j) = m*w j + ∑ i, b i*ray i j := by
      calc
        _ = t * (m*x j) := by ring
        _ = ∑ i, (m*q i + b i)*ray i j := by
          rw [eqn, mul_sum]; apply sum_congr rfl; intro i _
          dsimp [q,b]; rw [Nat.div_add_mod]; ring
        _ = _ := by simp [w,mul_sum,add_mul,sum_add_distrib,mul_assoc]
    let y j := t*x j-w j
    have hy (j : ι) : m*y j = ∑ i, b i*ray i j := by
      dsimp [y]; rw [Nat.mul_sub]; have := splitEq j; omega
    have le (j : ι) : y j ≤ x j := by
      apply Nat.le_of_mul_le_mul_left _ hm
      rw [hy,eqn]
      exact sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (no i))
    have wy (j : ι) : y j + w j = t*x j := by
      have H := splitEq j
      apply Nat.sub_add_cancel
      apply Nat.le_of_mul_le_mul_left _ hm
      omega
    have yl : legal row y := by
      have W : (∑ j, row j * (w j : ℤ)) = 0 := by
        simp only [w,Nat.cast_sum,Nat.cast_mul,mul_sum]
        rw [sum_comm]; apply sum_eq_zero; intro i _
        have H := congrArg ((q i : ℤ) * ·) (rlegal i)
        unfold legal at H; dsimp only at H; rw [mul_sum,mul_zero] at H
        convert H using 2; ring
      have H := congrArg ((t : ℤ) * ·) hx.1
      unfold legal at H ⊢
      dsimp only at H; rw [mul_sum,mul_zero] at H
      have eq : (∑ j, row j * (y j : ℤ)) + (∑ j, row j * (w j : ℤ)) =
          ∑ j, (t : ℤ)*(row j*(x j : ℤ)) := by
        rw [← sum_add_distrib]; apply sum_congr rfl; intro j _
        have h' : (y j : ℤ)+(w j : ℤ)=(t : ℤ)*(x j : ℤ) := by exact_mod_cast wy j
        rw [← mul_add,h']; ring
      omega
    rcases hx.2.2 y yl le with zero | same
    · have repr : rep x ray t := ⟨by omega,q,fun j => by simpa [zero,w] using (wy j).symm⟩
      exact (Nat.not_lt_of_ge (Nat.find_min' ex repr)) ht'
    · have repr : rep x ray (t-1) := by
        refine ⟨by omega,q,fun j => ?_⟩
        have H := wy j; rw [same] at H
        have ht1 : t-1+1=t := by omega
        have h' := congrArg (· * x j) ht1
        simp only [add_mul,one_mul] at h'
        change (t-1)*x j=w j
        omega
      have H := Nat.find_min' ex repr; change m ≤ t-1 at H; omega
  have bound := heightCount a big ha hit
  have total : m*norm x ≤ (∑ i, a i)*C := by
    simp only [norm,mul_sum,eqn]; rw [sum_comm,sum_mul]
    apply sum_le_sum; intro i _
    rw [← mul_sum]; exact Nat.mul_le_mul_left _ (bounded i)
  exact ⟨m,hm,by omega,by nlinarith only [total,Nat.mul_le_mul_right C bound]⟩

end SharpRow.Height

namespace SharpRow.Height
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def supp (x : ι → ℕ) := univ.filter (fun i => 0<x i)

omit [DecidableEq ι] in
private theorem signs {row : ι → ℤ} (hr : ∀ i, row i ≠ 0) {x : ι → ℕ}
    (hl : legal row x) (hx : x≠0) : (∃ i, 0<row i ∧ 0<x i) ∧ (∃ j, row j<0 ∧ 0<x j) := by
  have aux (w : ι → ℤ) (hw : ∀ i, w i≠0) (hz : legal w x) : ∃ i, w i<0 ∧ 0<x i := by
    by_contra! no
    have non (i : ι) : 0 ≤ w i*(x i : ℤ) := by
      by_cases h : w i<0
      · simp [show x i=0 by have := no i h; omega]
      · exact mul_nonneg (by omega) (by positivity)
    have zero := (sum_eq_zero_iff_of_nonneg (fun i _ => non i)).mp hz
    apply hx; funext i
    have h := zero i (mem_univ i)
    simpa [hw i] using h
  have hneg : legal (fun i => -row i) x := by simpa [legal,neg_mul] using hl
  obtain ⟨i,hi,xi⟩ := aux _ (by simpa using hr) hneg
  exact ⟨⟨i,by omega,xi⟩,aux row hr hl⟩

def two (i j : ι) (u v : ℕ) (k : ι) :=
  (if k=i then u else 0) + (if k=j then v else 0)

private theorem peel {row : ι → ℤ} (hr : ∀ i, row i≠0) {x : ι → ℕ}
    (hl : legal row x) (hx : x≠0) {C : ℕ}
    (hc : ∀ i j, i≠j → (row i).natAbs / ((row i).natAbs.gcd (row j).natAbs) +
       (row j).natAbs / ((row i).natAbs.gcd (row j).natAbs) ≤ C) :
    ∃ y r : ι → ℕ, ∃ d a : ℕ, 0<d ∧ legal row y ∧ legal row r ∧
      r≠0 ∧ norm r ≤ C ∧ (supp y).card < (supp x).card ∧
      (∀ k, d*x k = y k + a*r k) := by
  obtain ⟨⟨i,hi,xi⟩,⟨j,hj,xj⟩⟩ := signs hr hl hx
  have ij : i≠j := by rintro rfl; omega
  let A := (row i).natAbs
  let B := (row j).natAbs
  let g := A.gcd B
  let u := B/g
  let v := A/g
  have Ai : (A : ℤ)=row i := by simp [A,abs_of_pos hi]
  have Bj : (B : ℤ)= -row j := by simp [B,abs_of_neg hj]
  have Ag : v*g=A := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have Bg : u*g=B := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have Ap : 0<A := by omega
  have Bp : 0<B := by omega
  have up : 0<u := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at Bg; omega
  have vp : 0<v := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at Ag; omega
  let r := two i j u v
  have ri : r i=u := by simp [r,two,ij]
  have rj : r j=v := by simp [r,two,Ne.symm ij]
  have rn : norm r = u+v := by simp [norm,r,two,sum_add_distrib]
  have bal : A*u=B*v := by rw [← Ag,← Bg]; ring
  have zbal : row i*(u : ℤ)+row j*(v : ℤ)=0 := by
    have hh : (A : ℤ)*u = (B : ℤ)*v := by exact_mod_cast bal
    rw [Ai,Bj] at hh; linarith
  have rl : legal row r := by
    simpa [legal,r,two,Nat.cast_ite, mul_add,mul_ite,sum_add_distrib] using zbal
  obtain ⟨d,a,dp,le,w,wx,we⟩ : ∃ d a : ℕ, 0<d ∧ (∀ k, a*r k ≤ d*x k) ∧
      ∃ w, 0<x w ∧ a*r w=d*x w := by
    by_cases h : x i*v ≤ x j*u
    · refine ⟨u,x i,up,?_,i,xi,by rw [ri,mul_comm]⟩
      intro k; by_cases hki : k=i
      · subst k; rw [ri,mul_comm]
      by_cases hkj : k=j
      · subst k; simpa [rj,Nat.mul_comm] using h
      simp [r,two,hki,hkj]
    · refine ⟨v,x j,vp,?_,j,xj,by rw [rj,mul_comm]⟩
      intro k; by_cases hkj : k=j
      · subst k; rw [rj,mul_comm]
      by_cases hki : k=i
      · subst k; rw [ri,mul_comm v]; omega
      simp [r,two,hki,hkj]
  let y k := d*x k-a*r k
  have eqn (k) : d*x k=y k+a*r k := (Nat.sub_add_cancel (le k)).symm
  have yl : legal row y := by
    have h1 := congrArg ((d : ℤ)* ·) hl
    have h2 := congrArg ((a : ℤ)* ·) rl
    unfold legal at h1 h2 ⊢
    dsimp only at h1 h2; rw [mul_sum,mul_zero] at h1 h2
    have H : (∑ k, (d : ℤ)*(row k*x k)) =
        (∑ k, row k*(y k : ℤ)) + ∑ k, (a : ℤ)*(row k*r k) := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro k _
      have e : (d : ℤ)*x k = (y k : ℤ)+(a : ℤ)*r k := by exact_mod_cast eqn k
      linear_combination row k * e
    omega
  refine ⟨y,r,d,a,dp,yl,rl,?_,?_,?_,eqn⟩
  · intro H; have E := congrFun H i; simp [ri] at E; omega
  · rw [rn,add_comm]; exact hc i j ij
  · apply card_lt_card
    apply (ssubset_iff_of_subset ?_).mpr
    swap
    · intro k h; simp only [supp,mem_filter,mem_univ,true_and] at h ⊢
      by_contra! h0; have := eqn k; simp [Nat.eq_zero_of_le_zero h0] at this; omega
    · exact ⟨w,by simpa [supp] using wx,by simp [supp,y,we]⟩

end SharpRow.Height

namespace SharpRow.Height
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def circuitBound (row : ι → ℤ) (C : ℕ) := ∀ i j, i≠j →
  (row i).natAbs / ((row i).natAbs.gcd (row j).natAbs) +
  (row j).natAbs / ((row i).natAbs.gcd (row j).natAbs) ≤ C

private theorem sparse {row : ι → ℤ} (hr : ∀ i, row i≠0) {C : ℕ} (hc : circuitBound row C)
    (x : ι → ℕ) (hl : legal row x) (hx : x≠0) :
    ∃ l, l < (supp x).card ∧ ∃ ray : Fin l → ι → ℕ,
      (∀ i, legal row (ray i)) ∧ (∀ i, ray i≠0) ∧
      (∀ i, norm (ray i) ≤ C) ∧ ∃ m, rep x ray m := by
  obtain ⟨y,r,d,a,dp,yl,rl,rnz,rC,lt,eqn⟩ := peel hr hl hx hc
  by_cases h : y=0
  · obtain ⟨⟨i,hi,xi⟩,⟨j,hj,xj⟩⟩ := signs hr hl hx
    refine ⟨1,Finset.one_lt_card.mpr ⟨i,by simpa [supp] using xi,j,by simpa [supp] using xj,
      by rintro rfl; omega⟩,fun _ => r, fun _ => rl,fun _ => rnz,fun _ => rC,d,dp,fun _ => a,?_⟩
    intro j; simpa [h] using eqn j
  · obtain ⟨l,hlen,R,hL,hN,hC,m,hm,v,eqY⟩ := sparse hr hc y yl h
    refine ⟨l+1,by omega,Fin.cons r R,Fin.cases rl hL,Fin.cases rnz hN,
      Fin.cases rC hC,m*d,Nat.mul_pos hm dp,Fin.cons (m*a) v,?_⟩
    intro j
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [← eqY, Nat.mul_assoc,eqn,mul_add]
    ring
termination_by (supp x).card

/-- The three-column equality is obtained by taking the maximum over all
primitive relations and using the two-column circuits themselves. -/
theorem three_upper {row : ι → ℤ} (hr : ∀ i, row i≠0) (hs : Fintype.card ι=3)
    {x : ι → ℕ} (hx : primitive row x) {C : ℕ} (hc : circuitBound row C) :
    norm x ≤ C := by
  by_contra! long
  obtain ⟨l,hl,R,hL,hN,hC,ex⟩ := sparse hr hc x hx.1 hx.2.1
  have card := Finset.card_le_univ (supp x)
  obtain ⟨m,hm,hpos,ineq⟩ := height_from_rays hx R hL hN hC ex long
  have l2 : l ≤ 2 := by omega
  have gap := Nat.mul_lt_mul_of_pos_left long hm
  rcases (show l=0 ∨ l=1 ∨ l=2 by omega) with rfl | rfl | rfl
  · simp only [zero_mul] at ineq; omega
  · simp only [one_mul] at ineq; omega
  · have H : m ≤ m-2+2 := by omega
    nlinarith only [gap,ineq,Nat.mul_le_mul_right C H]

theorem strict_upper {row : ι → ℤ} (hr : ∀ i, row i≠0) (hs : 4 ≤ Fintype.card ι)
    {x : ι → ℕ} (hx : primitive row x) {C : ℕ} (hc : circuitBound row C) (hCpos : 0<C) :
    norm x < (Fintype.card ι-2)*C := by
  by_cases h : norm x ≤ C
  · have s : 2 ≤ Fintype.card ι-2 := by omega
    nlinarith [Nat.mul_le_mul_right C s]
  have long : C<norm x := by omega
  obtain ⟨l,hl,R,hL,hN,hC,ex⟩ := sparse hr hc x hx.1 hx.2.1
  have card := Finset.card_le_univ (supp x)
  obtain ⟨m,hm,_,ineq⟩ := height_from_rays hx R hL hN hC ex long
  let s := Fintype.card ι
  have ls : l ≤ s-1 := by dsimp [s]; omega
  have hd : 2 ≤ s-2 := by dsimp [s]; omega
  change norm x < (s-2)*C
  by_contra! H
  have H1 := Nat.mul_le_mul_left m H
  have S : s-2+1=s-1 := by dsimp [s]; omega
  by_cases eq : l=s-1
  · have extra : m < m-2+l := by dsimp [s] at *; omega
    have X := Nat.mul_lt_mul_of_pos_right extra hCpos
    rw [eq,← S] at ineq
    nlinarith
  · have hle : l ≤ s-2 := by omega
    have X := Nat.mul_le_mul_right (m*C) hle
    by_cases lz : l=0
    · subst l; simp at ineq; omega
    · have extra : 0<(m-2+l)*C := Nat.mul_pos (by omega) hCpos
      nlinarith only [ineq,H1,X,extra]

#print axioms three_upper
#print axioms strict_upper
end SharpRow.Height
