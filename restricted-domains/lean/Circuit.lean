import Arithmetic
open Finset
namespace Grid
def Built (B n : ℕ) (x : ℝ) := ∃ e : Calc B, nodes e ≤ n ∧ meaning e = x
variable {B m n : ℕ} {x y : ℝ}
theorem literal {a : ℕ} (h : a ≤ B) : Built B 1 a :=
  ⟨.lit a h,by simp [nodes],by simp [meaning]⟩
theorem badd (hx : Built B m x) (hy : Built B n y) : Built B (m+n+1) (x+y) := by
  obtain ⟨a,h,rfl⟩ := hx
  obtain ⟨b,k,rfl⟩ := hy
  exact ⟨.plus a b,by simp only [nodes];omega,by simp [meaning]⟩
theorem bmul (hx : Built B m x) (hy : Built B n y) : Built B (m+n+1) (x*y) := by
  obtain ⟨a,h,rfl⟩ := hx
  obtain ⟨b,k,rfl⟩ := hy
  exact ⟨.times a b,by simp only [nodes];omega,by simp [meaning]⟩
theorem bsub (hx : Built B m x) (hy : Built B n y) : Built B (m+n+2) (x-y) := by
  obtain ⟨b,k,rfl⟩ := hy
  rw [sub_eq_add_neg,show m+n+2=m+(n+1)+1 by omega]
  exact badd (m:=m) (n:=n+1) hx (show Built B (n+1) (-meaning b) from
    ⟨.neg b,by simp only [nodes];omega,by simp [meaning]⟩)
theorem bdiv (hx : Built B m x) {d : ℕ} (hd : 0 < d) (h : d ≤ B) :
    Built B (m+1) (x/d) := by
  obtain ⟨a,k,rfl⟩ := hx
  exact ⟨.over a d hd h,by simp only [nodes];omega,by simp [meaning]⟩
theorem bfloor (hx : Built B m x) : Built B (m+1) (⌊x⌋:ℝ) := by
  obtain ⟨a,k,rfl⟩ := hx
  exact ⟨.down a,by simp only [nodes];omega,by simp [meaning]⟩
theorem bsum {I : Type} (f : I → ℝ) (h : ∀ i, Built B m (f i)) (s : Finset I) :
    Built B (1+s.card*(m+1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (literal (Nat.zero_le B))
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul]
    convert badd (h i) ih using 1
    omega

theorem compare_exact (a b : Calc B) :
    meaning a < meaning b ↔ (runQ a).1*(runQ b).2 < (runQ b).1*(runQ a).2 := by
  obtain ⟨ha,ea⟩ := runQ_correct a
  obtain ⟨hb,eb⟩ := runQ_correct b
  rw [ea,eb,div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast
end Grid
