import Prune
import LinearDelta
open Set
namespace Delta
variable {n m : ℕ} (A : Fin m → IV n) (b : IV m)

/-- A projected feasibility query with one signed coordinate constrained. -/
def survives (x : IV n) : Prop := feasible A b x ∧
  ¬ ∃ (j : Fin n) (u : IV n), (1 ≤ u j ∨ u j ≤ -1) ∧
    feasible A b (x+u) ∧ feasible A b (x-u)

theorem projection (x : IV n) : survives A b x ↔ irred A b x := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h, fun u hu hv => ?_⟩
    ext j
    by_contra hj
    change u j ≠ 0 at hj
    exact k ⟨j,u,by omega,hu,hv⟩
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    rintro ⟨j,u,s,p,q⟩
    rw [k u p q] at s
    simp at s

/-- Exact projected listing and vertex labels, including empty finite inputs. -/
theorem bounded_listing (fin : {x | feasible A b x}.Finite) :
    let C := castV '' {x | survives A b x}
    convexHull ℝ C = convexHull ℝ (castV '' {x | feasible A b x}) ∧
      {x ∈ C | x ∉ convexHull ℝ (C \ {x})} = vertices A b := by
  have E : {x | survives A b x} = {x | irred A b x} := Set.ext (projection A b)
  dsimp only
  rw [E]
  have h : {x | irred A b x} ⊆ {x | feasible A b x} := fun _ hx => hx.1
  have inside := (image_mono (f := castV) h).trans (subset_convexHull ℝ _)
  have compact := (fin.image castV).isCompact_convexHull ℝ
  exact ⟨Candidates.generate compact (convex_convexHull ℝ _) ((fin.subset h).image castV)
    inside extreme_irred, Candidates.prune compact (convex_convexHull ℝ _)
    ((fin.subset h).image castV) inside extreme_irred⟩
#print axioms projection
#print axioms bounded_listing
end Delta
