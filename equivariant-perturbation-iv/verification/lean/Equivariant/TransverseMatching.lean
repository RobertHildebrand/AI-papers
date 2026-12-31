import Equivariant.TransverseCoordinates
import Equivariant.EdgeGeometry

namespace Equivariant

lemma normal_scaled_base (q : ℕ) (i j : ℤ) (d : EdgeDirection) :
    edgeNormal d ((i:ℝ)/q,(j:ℝ)/q)=edgeNormal d ((i:ℝ),(j:ℝ))/q := by
  cases d <;> simp [edgeNormal] <;> ring

lemma edge_carrier_normal (q : ℕ) (i j : ℤ) (d : EdgeDirection)
    (x : Point) (hx : x ∈ (GridFace.edge i j d).carrier q) :
    edgeNormal d x=edgeNormal d ((i:ℝ)/q,(j:ℝ)/q) := by
  obtain ⟨t,_,rfl⟩ := hx
  change edgeNormal d (((i:ℝ)/q,(j:ℝ)/q)+(t/q) • edgeVector d)=_
  rw [map_add,map_smul,(normal_on_edge d d).mpr rfl,smul_zero,add_zero]

/-- The transverse coordinates of two triangles in a valid relation
match by t or 1-t. This derives the orientation from the original face
geometry, with no transverse matching hypothesis left over. -/
theorem valid_triangle_transverse_parameters (q : ℕ) (hq : 0 < q)
    (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (d : EdgeDirection) (b₂ b₃ : Bool)
    (hv : (FaceTriple.mk (.edge i₁ j₁ d) (.triangle i₂ j₂ b₂) (.triangle i₃ j₃ b₃)).Valid q) :
    ∃ reverse : Bool, ∀ s t : ℝ,
      edgeNormal d ((i₁:ℝ)/q,(j₁:ℝ)/q)+edgeNormal d (triangleTransverse q i₂ j₂ b₂ d s)=
        edgeNormal d (triangleTransverse q i₃ j₃ b₃ d t) ↔ t=edgeParameter reverse s := by
  let A := edgeNormal d ((i₁:ℝ),(j₁:ℝ))+edgeNormal d ((i₂:ℝ),(j₂:ℝ))
  let B := edgeNormal d ((i₃:ℝ),(j₃:ℝ))
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hparam : ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ t ∈ Set.Icc (0:ℝ) 1,
      A+orientationSign b₂*s=B+orientationSign b₃*t := by
    intro s hs
    obtain ⟨x,hx,hxy⟩ := hv.2.1 (triangleTransverse q i₂ j₂ b₂ d s)
      (triangleTransverse_mem q i₂ j₂ b₂ d s hs)
    obtain ⟨t,ht,he⟩ := triangle_transverse_covers q i₃ j₃ b₃ d _ hxy
    rw [map_add,edge_carrier_normal q i₁ j₁ d x hx,normal_scaled_base,
      triangleTransverse_normal,triangleTransverse_normal,←add_div,div_left_inj' hq0] at he
    refine ⟨t,ht,?_⟩
    dsimp [A,B]
    linarith
  obtain ⟨r,hr⟩ := oriented_interval_parameter A B b₂ b₃ hparam
  refine ⟨r,?_⟩
  intro s t
  rw [normal_scaled_base,triangleTransverse_normal,triangleTransverse_normal,
    ←add_div,div_left_inj' hq0]
  convert hr s t using 1 <;> dsimp [A,B] <;> congr 1 <;> ring

end Equivariant
