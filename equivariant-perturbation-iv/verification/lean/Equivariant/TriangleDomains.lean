import Equivariant.TriangulationGeometry
import Equivariant.AdditiveDomains
import Equivariant.FaceEquations

namespace Equivariant

lemma triangle_convex (q : ℕ) (hq : 0 < q) (i j : ℤ) (b : Bool) :
    Convex ℝ (triangle q i j b) := by
  let f : Point →ₗ[ℝ] ℝ := (q:ℝ) • LinearMap.fst ℝ ℝ ℝ
  let g : Point →ₗ[ℝ] ℝ := (q:ℝ) • LinearMap.snd ℝ ℝ ℝ
  cases b
  · have he : triangle q i j false = {x : Point |
        f x ≤ i ∧ g x ≤ j ∧ (i:ℝ)+j-1 ≤ (f+g) x} := by
      ext x
      simp only [triangle_negative_iff q hq,f,g,LinearMap.add_apply,
        LinearMap.smul_apply,LinearMap.fst_apply,LinearMap.snd_apply,smul_eq_mul,mul_add,Set.mem_setOf_eq]
    rw [he]
    exact (convex_halfSpace_le f.isLinear _).inter
      ((convex_halfSpace_le g.isLinear _).inter (convex_halfSpace_ge (f+g).isLinear _))
  · have he : triangle q i j true = {x : Point |
        (i:ℝ) ≤ f x ∧ (j:ℝ) ≤ g x ∧ (f+g) x ≤ i+j+1} := by
      ext x
      simp only [triangle_positive_iff q hq,f,g,LinearMap.add_apply,
        LinearMap.smul_apply,LinearMap.fst_apply,LinearMap.snd_apply,smul_eq_mul,mul_add,Set.mem_setOf_eq]
    rw [he]
    exact (convex_halfSpace_ge f.isLinear _).inter
      ((convex_halfSpace_ge g.isLinear _).inter (convex_halfSpace_le (f+g).isLinear _))

lemma triangle_interior_nonempty (q : ℕ) (hq : 0 < q) (i j : ℤ) (b : Bool) :
    (interior (triangle q i j b)).Nonempty := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  cases b
  · let U : Set Point := {x | q*x.1 < (i:ℝ) ∧ q*x.2 < (j:ℝ) ∧ i+j-1 < q*(x.1+x.2)}
    have ho : IsOpen U :=
      (isOpen_lt (continuous_const.mul continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_const.mul continuous_snd) continuous_const).inter
        (isOpen_lt continuous_const (continuous_const.mul (continuous_fst.add continuous_snd))))
    have hs : U ⊆ triangle q i j false := by
      intro x hx
      exact (triangle_negative_iff q hq i j x).mpr ⟨hx.1.le,hx.2.1.le,hx.2.2.le⟩
    refine ⟨(((i:ℝ)-1/3)/q,((j:ℝ)-1/3)/q),interior_maximal hs ho ?_⟩
    dsimp [U]
    field_simp
    constructor
    · nlinarith
    constructor <;> nlinarith
  · let U : Set Point := {x | (i:ℝ) < q*x.1 ∧ (j:ℝ) < q*x.2 ∧ q*(x.1+x.2) < i+j+1}
    have ho : IsOpen U :=
      (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
      ((isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter
        (isOpen_lt (continuous_const.mul (continuous_fst.add continuous_snd)) continuous_const))
    have hs : U ⊆ triangle q i j true := by
      intro x hx
      exact (triangle_positive_iff q hq i j x).mpr ⟨hx.1.le,hx.2.1.le,hx.2.2.le⟩
    refine ⟨(((i:ℝ)+1/3)/q,((j:ℝ)+1/3)/q),interior_maximal hs ho ?_⟩
    dsimp [U]
    field_simp
    constructor
    · nlinarith
    constructor <;> nlinarith

/-- The feasible domain of a valid three-triangle relation is convex and
has nonempty ordinary interior. All mesh geometry needed for this claim is
proved here, rather than passed in as an extra interval-lemma hypothesis. -/
theorem three_triangle_domain (q : ℕ) (hq : 0 < q)
    (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (b₁ b₂ b₃ : Bool)
    (hv : (FaceTriple.mk (.triangle i₁ j₁ b₁) (.triangle i₂ j₂ b₂)
      (.triangle i₃ j₃ b₃)).Valid q) :
    let I := triangle q i₁ j₁ b₁
    let J := triangle q i₂ j₂ b₂
    let K := triangle q i₃ j₃ b₃
    Convex ℝ (additiveDomain I J K) ∧ (interior (additiveDomain I J K)).Nonempty := by
  dsimp only
  exact ⟨additiveDomain_convex (triangle_convex q hq _ _ _)
      (triangle_convex q hq _ _ _) (triangle_convex q hq _ _ _),
    additiveDomain_interior_nonempty (triangle_convex q hq _ _ _)
      (triangle_convex q hq _ _ _) (triangle_convex q hq _ _ _)
      (triangle_interior_nonempty q hq _ _ _) (triangle_interior_nonempty q hq _ _ _)
      (triangle_interior_nonempty q hq _ _ _) hv⟩

end Equivariant
