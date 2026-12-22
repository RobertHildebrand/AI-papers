import PSplit
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Param
open Grid Body
set_option maxHeartbeats 180000
variable {J N : Type} [Fintype J] [Fintype N]

theorem sym_sub (j : J) (A B : Finset (J → ℝ)) (h : ∃ b, ∀ x ∈ B, b-x ∈ B)
    (sub : B ⊆ A) :
    vnum B ≤ 2 * cap (chart j false) A :=
  Nat.le_trans (Param.symmetric j B h)
    (Nat.mul_le_mul_left 2 (cap_mono (chart j false) sub))

theorem flip_all [DecidableEq J] (a : J → J → ℤ) (b : J → ℤ) (q : J → ℕ) :
    ∃ z, ∀ x ∈ (gridZ a b q).image vec, z - x ∈ (gridZ a b q).image vec := by
  let h := b+b+∑ i, ((q i:ℤ)-1) • a i
  refine ⟨vec h,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hy
  let v : Pts q := fun i => ⟨q i - 1 - (u i).val,by have := (u i).isLt; omega⟩
  have eq : pointZ a b v + pointZ a b u = h := by
    unfold pointZ h
    rw [add_add_add_comm,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← add_smul]
    have hi : ((v i).val:ℤ) + (u i).val = (q i:ℤ)-1 := by
      have := (u i).isLt
      simp only [v]
      omega
    rw [hi]
  rw [← eq,vadd,add_sub_cancel_right]
  exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ v))

theorem grid_chart [DecidableEq J] (j : J) (S : Finset (J → ℤ)) (a : J → J → ℤ) (b : J → ℤ) (q : J → ℕ)
    (sub : gridZ a b q ⊆ S) :
    vnum ((gridZ a b q).image vec) ≤ 2 * cap (chart j false) (S.image vec) :=
  sym_sub j (S.image vec) ((gridZ a b q).image vec) (flip_all a b q)
    (Finset.image_mono vec sub)

theorem chart_factor [DecidableEq J] (S : Finset (J → ℤ))
    (sat : closedZ S) (hn : S.Nonempty) (j : J) :
    vnum (S.image vec) ≤ loss J * (2 * cap (chart j false) (S.image vec)) := by
  haveI : Nonempty J := ⟨j⟩
  obtain ⟨q,a,b,_,_,odd,sub,_,ub⟩ := reduction S sat hn Fintype.card_pos j
  have v := grid_chart j S a b q sub
  rw [(grid_eq a b q (lift_basis a odd)).2] at v
  exact Nat.le_trans ub (Nat.mul_le_mul_left (loss J) v)

theorem score_step (d m n : ℕ) (x : ℝ) (e : x ≤ constD d * (m:ℝ)) (h : m ≤ 2*n) :
    x ≤ constD d * (2 * (n:ℝ)) := by
  exact e.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by unfold constD; positivity))

variable {I : Type} [Fintype I] [DecidableEq I]
theorem grid_score (S : Finset (Option I → ℤ)) (j : Option I) {x} (hx : x ∈ scores S) :
    x ≤ constD (Fintype.card I) * (2 * (cap (chart j false) (S.image vec):ℝ)) := by
  obtain ⟨q,⟨dy,mx,a,b,odd,sub⟩,s,e,low⟩ := hx
  let P := gridZ a b q
  have hp : x ∈ scores P := ⟨q,⟨dy,mx,a,b,odd,Subset.refl P⟩,s,e,low⟩
  exact score_step (Fintype.card I) (vnum (P.image vec)) (cap (chart j false) (S.image vec))
    x (score_lower P hp) (grid_chart j S a b q sub)
end Param
