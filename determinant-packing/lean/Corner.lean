import Dyadic
open Finset
namespace Dyadic
variable {n : ℕ} {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
def occ (φ : Vec n →+ G) (j : Vec n) :=
  univ.sup (fun t => ((box j).filter fun x => φ x = t).card)
lemma cap (φ : Vec n →+ G) (j : Vec n) : capped φ j (occ φ j) :=
  fun t => le_sup (f := fun u => ((box j).filter fun x => φ x = u).card) (mem_univ t)
lemma occ_pos (φ : Vec n →+ G) (j : Vec n) : 0 < occ φ j :=
  by
    refine lt_of_lt_of_le ?_ (cap φ j (φ 0))
    exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem.mpr (fun i => by simp), rfl⟩⟩
theorem full_fiber (φ : Vec n →+ G) (t : G) (h : Vec n → Vec n)
    (hb : ∀ x, x ∈ box (h x)) :
    Summable (fun x => if φ x = t then 1 / (occ φ (h x) : ℝ)^2 else 0) ∧
    (∑' x, if φ x = t then 1 / (occ φ (h x) : ℝ)^2 else 0) ≤
      (Fintype.card G : ℝ) * (3/2:ℝ)^n := by
  let f := fun x => if φ x = t then 1 / (occ φ (h x) : ℝ)^2 else 0
  have nn : 0 ≤ f := by intro x; change 0 ≤ f x; unfold f; split <;> positivity
  have ub (F : Finset (Vec n)) : ∑ x ∈ F, f x ≤ (Fintype.card G : ℝ) * (3/2:ℝ)^n := by
    let b := F.sup (fun x => univ.sup (h x))
    let T := F.filter fun x => φ x = t
    have L (x) (hx : x ∈ T) (i) : h x i ≤ b :=
      le_sup_of_le (mem_filter.mp hx).1 (le_sup (mem_univ i))
    unfold f
    rw [← sum_filter]
    refine (weighted φ t T h (fun x => occ φ (h x)) b
      (fun _ hx => (mem_filter.mp hx).2) (fun x _ => hb x)
      L (fun x _ => cap φ (h x)) (fun x _ => occ_pos φ (h x))).trans ?_
    have e : (1/2:ℝ)^(b+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
      (sub_le_self _ (by positivity)) n) (by positivity)
  exact ⟨summable_of_sum_le nn ub, Real.tsum_le_of_sum_le nn ub⟩

theorem injective_count (φ : Vec n →+ G) (t : G) (F : Finset (Vec n))
    (h : Vec n → Vec n) (b : ℕ)
    (hf : ∀ x ∈ F, φ x = t) (hb : ∀ x ∈ F, x ∈ box (h x))
    (hl : ∀ x ∈ F, ∀ i, h x i ≤ b)
    (hi : ∀ x ∈ F, Set.InjOn φ ↑(box (h x))) :
    (F.card : ℝ) ≤ (Fintype.card G : ℝ) * (3/2 - (1/2:ℝ)^(b+1))^n := by
  have C (x) (hx : x ∈ F) : capped φ (h x) 1 := by
    intro u
    apply card_le_one.mpr
    intro a ha z hz
    obtain ⟨ha, e⟩ := mem_filter.mp ha
    obtain ⟨hz, g⟩ := mem_filter.mp hz
    exact hi x hx ha hz (e.trans g.symm)
  simpa using weighted φ t F h (fun _ => 1) b hf hb hl C (fun _ _ => by decide)

#print axioms full_fiber
#print axioms injective_count
end Dyadic
