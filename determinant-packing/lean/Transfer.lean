import Corner
open Finset Dyadic
namespace Transfer
variable {n : ℕ} {α ι : Type}
/-- The polyhedral application supplies the injective slack maps, their fiber
membership and the volume bound on the sum of group orders. -/
theorem families (F : Finset α) (I : Finset ι)
    (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, DecidableEq (G i)]
    [∀ i, Fintype (G i)] (φ : ∀ i, Vec n →+ G i) (t : ∀ i, G i)
    (s : ι → α → Vec n) (h : Vec n → Vec n)
    (hb : ∀ x, x ∈ box (h x))
    (inj : ∀ i ∈ I, Set.InjOn (s i) ↑F)
    (fiber : ∀ i ∈ I, ∀ x ∈ F, φ i (s i x) = t i)
    (m : α → ℕ)
    (att : ∀ x ∈ F, ∃ i ∈ I, m x = occ (φ i) (h (s i x))) :
    ∑ x ∈ F, 1 / (m x : ℝ)^2 ≤ (∑ i ∈ I, (Fintype.card (G i) : ℝ)) * (3/2:ℝ)^n := by
  classical
  let w := fun (i : ι) (z : Vec n) =>
    if (φ i) z = t i then 1 / (occ (φ i) (h z) : ℝ)^2 else 0
  have pos (i : ι) (z : Vec n) : 0 ≤ w i z := by unfold w; split <;> positivity
  have L (x : α) (hx : x ∈ F) : 1 / (m x : ℝ)^2 ≤ ∑ i ∈ I, w i (s i x) := by
    obtain ⟨i,hi,e⟩ := att x hx
    have E : 1 / (m x : ℝ)^2 = w i (s i x) := by simp [w, e, fiber i hi x hx]
    rw [E]
    exact single_le_sum (f := fun j => w j (s j x)) (fun j _ => pos j _) hi
  refine (sum_le_sum L).trans ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun i hi => ?_
  have u := full_fiber (φ i) (t i) h hb
  rw [← sum_image (f := w i) (inj i hi)]
  exact (u.1.sum_le_tsum _ (fun z _ => pos i z)).trans u.2

theorem threshold (F : Finset α) (m : α → ℕ) (M : ℕ) (C : ℝ)
    (pos : ∀ x ∈ F, 0 < m x)
    (bound : ∑ x ∈ F, 1 / (m x : ℝ)^2 ≤ C) :
    ((F.filter fun x => m x ≤ M).card : ℝ) ≤ (M : ℝ)^2 * C := by
  let T := F.filter fun x => m x ≤ M
  have h (x : α) (hx : x ∈ T) : (1:ℝ) ≤ (M : ℝ)^2 * (1 / (m x : ℝ)^2) := by
    obtain ⟨hx,hm⟩ := mem_filter.mp hx
    have P : (0:ℝ) < m x := by exact_mod_cast pos x hx
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), _root_.one_mul, _root_.mul_one]
    exact pow_le_pow_left₀ P.le (by exact_mod_cast hm) _
  have e := sum_le_sum h
  rw [sum_const, nsmul_eq_mul, _root_.mul_one, ← mul_sum] at e
  exact e.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)).trans bound)
      (by positivity))
#print axioms families
#print axioms threshold
end Transfer
