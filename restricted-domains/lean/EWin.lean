import ETile
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]

theorem win_many (q l : J → ℕ) (d : J → J) (M : ℕ) (k u : Pts l)
    (r x y : J → ℝ) (hd : ∀ i, l (d i) = 1)
    (hr : ∀ i, 1 < l i → 0 < (M:ℝ)*r (d i) ∧ 0 ≤ r i ∧ r i ≤ (M:ℝ)*r (d i))
    (hy : y ∈ rect q) (lt : x ≠ y → form r y < form r x) (ne : x ≠ y ∨ k ≠ u) :
    form (tiltK r d M k) (place q d M u y) < form (tiltK r d M k) (place q d M k x) := by
  rw [eval_many _ _ _ _ _ _ _ _ hd,eval_many _ _ _ _ _ _ _ _ hd]
  apply add_lt_add_right
  let f := fun i => 4*(q i:ℝ)*(k i).val*r i+6*(q i:ℝ)*((k i).val:ℝ)^2*((M:ℝ)*r (d i))
  have aux (i : J) : 0 ≤ y i ∧ y i < q i := by
    obtain ⟨v,hv,rfl⟩ := (mem_rect _).mp hy
    exact ⟨by unfold emb; positivity,by unfold emb;exact_mod_cast hv i⟩
  have h (i : J) : ((k i).val = 0 ∧ (u i).val = 0) ∨
      (0 < (M:ℝ)*r (d i) ∧ 0 ≤ r i ∧ r i ≤ (M:ℝ)*r (d i)) := by
    by_cases e : 1 < l i
    · exact Or.inr (hr i e)
    have := (k i).isLt
    have := (u i).isLt
    left;omega
  have hs (i : J) := weighted (q i) (y i) (r i) (M*r (d i)) ((aux i).1.trans_lt (aux i).2)
    (aux i).1 (aux i).2 (k i).val (u i).val (h i)
  have eq (i : J) : tiltK r d M k i * drift (q i) (k i).val (x i) -
      ((M:ℝ)*r (d i))*charge (q i) (k i).val (x i) = r i*x i + f i := by
    unfold tiltK drift charge f;ring
  simp_rw [eq]
  by_cases he : x = y
  · subst y
    apply sum_lt_sum (fun i _ => (hs i).1)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (ne.resolve_left (not_not.mpr rfl))
    exact ⟨i,mem_univ _,(hs i).2 (fun e => hi (Fin.ext e))⟩
  apply lt_of_le_of_lt (sum_le_sum (s:=univ) (fun i _ => (hs i).1))
  change (∑ i, (r i*y i+f i)) < ∑ i, (r i*x i+f i)
  have e (v : J → ℝ) : (∑ i, (r i*v i+f i)) = form r v + ∑ i, f i :=
    sum_add_distrib
  rw [e y,e x]
  exact add_lt_add_left (lt he) _
end Sector
