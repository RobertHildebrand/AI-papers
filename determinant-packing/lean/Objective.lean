import Levels
import LinearDelta
open MeasureTheory Finset Delta
noncomputable section
namespace Radial
variable {n m : ℕ} {A : Fin m → IV n} {b : IV m}

def profile (n : ℕ) (r : ℝ) :=
  (3-2*r)^n * (1+2*n/(3-2*r)*(1-r))

/-- One objective. Zero-weight points need no cap hypotheses. -/
theorem objective {α : Type} (F : Finset α) (w t : α → ℝ) (n : ℕ) (r K : ℝ)
    (hr : r ≤ 1) (hk : 0 ≤ K)
    (heights : ∀ x ∈ F, 0 < w x → 0 ≤ t x ∧ t x ≤ 1-r)
    (pack : ∀ G : Finset α, G ⊆ F → ∀ z : ℝ, 0 ≤ z →
      (∀ x ∈ G, 0 < w x ∧ z ≤ t x) →
      ∀ x ∈ G, (G.card : ℝ)*w x ≤ (3-2*r+2*(t x-z))^n*K) :
    ∑ x ∈ F, w x ≤ profile n r * K := by
  classical
  let P := F.filter fun x => 0 < w x
  have le : ∑ x ∈ F, w x ≤ ∑ x ∈ P, w x := by
    unfold P
    rw [sum_filter]
    exact sum_le_sum fun x _ => by split <;> linarith
  refine le.trans ?_
  have h := polynomial P w t n (3-2*r) (1-r) K (by linarith) (by linarith) hk
    (fun x hx => heights x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
    (fun G hg z hz l => pack G (hg.trans (filter_subset _ _)) z hz
      fun x hx => ⟨(mem_filter.mp (hg hx)).2, l x hx⟩)
  unfold profile
  exact h.trans_eq (by ring)

/-- Volume restricted to the signed row hull may be used for μ.
The geometric hypotheses concern mass, cap packing and a single radial moment. -/
theorem weighted_count (μ : Measure (V n)) (w t : V n → IV n → ℝ)
    (r : V n → ℝ) (K mass total : ℝ)
    (rank : ∃ g, (rows (realRows A) g).det ≠ 0)
    (rad : ∀ c, r c ≤ 1) (hk : 0 ≤ K) (hm : 0 < mass)
    (int : ∀ x, irred A b x → Integrable (fun c => w c x) μ)
    (supply : ∀ x, irred A b x → mass ≤ ∫ c, w c x ∂μ)
    (heights : ∀ c x, irred A b x → 0 < w c x → 0 ≤ t c x ∧ t c x ≤ 1-r c)
    (pack : ∀ c, ∀ G : Finset (IV n), ∀ z : ℝ, 0 ≤ z →
      (∀ x ∈ G, irred A b x ∧ 0 < w c x ∧ z ≤ t c x) →
      ∀ x ∈ G, (G.card : ℝ)*w c x ≤ (3-2*r c+2*(t c x-z))^n*K)
    (ri : Integrable (fun c => profile n (r c)) μ)
    (moment : (∫ c, profile n (r c) ∂μ) ≤ total) :
    (vertices A b).ncard ≤ {x | irred A b x}.ncard ∧
    ({x | irred A b x}.ncard : ℝ) ≤ total*K/mass := by
  classical
  obtain ⟨g,hg⟩ := rank
  obtain ⟨f,hf⟩ := getBest g hg
  have fin := (linear_delta A b _ ⟨g,hg⟩ hf.2).1
  let : Finite ↥{x | irred A b x} := fin
  let F := fin.toFinset
  have irr (x) (hx : x ∈ F) : irred A b x := fin.mem_toFinset.mp hx
  have cost (c : V n) : ∑ x ∈ F, w c x ≤ profile n (r c)*K :=
    objective F (w c) (t c) n (r c) K (rad c) hk (fun x hx => heights c x (irr x hx))
      (fun G sub z hz h => pack c G z hz fun x hx => ⟨irr x (sub hx),h x hx⟩)
  have h := integral_mono (integrable_finsetSum F (fun x hx => int x (irr x hx)))
    (ri.mul_const K) cost
  rw [integral_finsetSum F (fun x hx => int x (irr x hx)), integral_mul_const] at h
  have lower := sum_le_sum (s := F) (fun x hx => supply x (irr x hx))
  rw [sum_const,nsmul_eq_mul] at lower
  refine ⟨(Set.ncard_le_ncard extreme_irred (fin.image _)).trans Set.ncard_image_le,?_⟩
  rw [le_div_iff₀ hm,← fin.coe_toFinset, Set.ncard_coe_finset]
  exact lower.trans (h.trans (mul_le_mul_of_nonneg_right moment hk))
#print axioms objective
#print axioms weighted_count
end Radial
