import Equivariant.GridCharts

namespace Equivariant

lemma unitTriangleChart_image (q : ℕ) (hq : 0 < q) (i j : ℤ) (b : Bool) (z : Point) :
    (q:ℝ) • z ∈ unitTriangleChart i j b '' standardTriangle ↔ z ∈ triangle q i j b := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  constructor
  · rintro ⟨v,hv,he⟩
    refine ⟨v,hv,?_⟩
    apply (smul_right_injective Point hq0)
    dsimp only
    rw [unitTriangleChart_scale q hq,he]
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v,hv,(unitTriangleChart_scale q hq i j b v).symm⟩

lemma squareFlip_edgeParameter (missing : SquareCorner) (x : Point) :
    squareFlip missing x=(edgeParameter (!missing.1) x.1,edgeParameter (!missing.2) x.2) := by
  rcases missing with ⟨a,b⟩
  cases a <;> cases b <;> rfl

/-- The exact feasible domain after orienting the two edges. This is the
geometric premise used by the canonical separability equivalence. -/
theorem two_edge_parameter_domain (q : ℕ) (hq : 0 < q)
    (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (d e : EdgeDirection) (h : d ≠ e) (b : Bool)
    (hv : (FaceTriple.mk (.edge i₁ j₁ d) (.edge i₂ j₂ e) (.triangle i₃ j₃ b)).Valid q) :
    ∃ r₁ r₂ : Bool, ∀ s t : ℝ,
      edgePoint q i₁ j₁ d (edgeParameter r₁ s)+edgePoint q i₂ j₂ e (edgeParameter r₂ t)
        ∈ triangle q i₃ j₃ b ↔ (s,t) ∈ standardTriangle := by
  obtain ⟨missing,hm⟩ := two_edge_triangle_normalization q hq _ _ _ _ _ _ d e h b hv
  refine ⟨!missing.1,!missing.2,?_⟩
  intro s t
  have hn := normalized_domain_iff (edgeSumChart (i₁+i₂,j₁+j₂) d e h)
    (unitTriangleChart i₃ j₃ b '' standardTriangle) missing hm (s,t)
  rw [squareFlip_edgeParameter,←edgeSumChart_scale q hq,
    unitTriangleChart_image q hq] at hn
  exact hn

end Equivariant
