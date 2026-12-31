import Equivariant.NodalTent
import Equivariant.TriangulationTransport

namespace Equivariant

lemma triangle_scale (m q : ℕ) (hm : 0 < m) (hq : 0 < q)
    (i j : ℤ) (b : Bool) (x : Point) (hx : x ∈ triangle (m*q) i j b) :
    (q:ℝ) • x ∈ triangle m i j b := by
  obtain ⟨y,hy,rfl⟩ := hx
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  refine ⟨y,hy,?_⟩
  ext <;> simp only [Nat.cast_mul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp

/-- Scaling the argument by q scales the mesh denominator by q. -/
theorem piecewiseAffine_scale (m q : ℕ) (hm : 0 < m) (hq : 0 < q)
    (u : Point → ℝ) (hu : PiecewiseAffine m u) :
    PiecewiseAffine (m*q) (fun x => u ((q:ℝ) • x)) := by
  refine ⟨hu.1.comp (by fun_prop : Continuous (fun x : Point => (q:ℝ) • x)),?_⟩
  intro i j b
  obtain ⟨a,c,d,he⟩ := hu.2 i j b
  refine ⟨a*q,c*q,d,?_⟩
  intro x hx
  dsimp only
  rw [he _ (triangle_scale m q hm hq i j b x hx)]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma interiorTent_integer_zero (m : ℕ) (hm : 3 ≤ m) (i j : ℤ) :
    interiorTent m ((i:ℝ),(j:ℝ))=0 := by
  by_cases h : ((i:ℝ),(j:ℝ)) ∈ standardTriangle
  · dsimp [standardTriangle] at h
    have hi : 0 ≤ i := by exact_mod_cast h.1
    have hj : 0 ≤ j := by exact_mod_cast h.2.1
    have hij : i+j ≤ 1 := by exact_mod_cast h.2.2
    have hz : i=0 ∨ j=0 := by omega
    apply interiorTent_boundary m hm
    rcases hz with rfl | rfl <;> simp
  · exact interiorTent_outside m hm _ h

noncomputable def baseTent (q m : ℕ) (x : Point) : ℝ := interiorTent m ((q:ℝ) • x)

lemma baseTent_piecewiseAffine (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m) :
    PiecewiseAffine (m*q) (baseTent q m) :=
  piecewiseAffine_scale m q (by omega) hq _ (interiorTent_piecewiseAffine m (by omega))

lemma baseTent_zero_grid (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m)
    (x : Point) (hx : OnGrid q x) : baseTent q m x=0 := by
  obtain ⟨i,j,rfl⟩ := hx
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have he : (q:ℝ) • ((i:ℝ)/q,(j:ℝ)/q)=((i:ℝ),(j:ℝ)) := by
    ext <;> dsimp <;> field_simp
  unfold baseTent
  rw [he]
  exact interiorTent_integer_zero m hm i j

lemma baseTent_outside (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m)
    (x : Point) (hx : x ∉ triangle q 0 0 true) : baseTent q m x=0 := by
  apply interiorTent_outside m hm
  intro h
  apply hx
  rw [triangle_positive_iff q hq]
  simpa [standardTriangle,mul_add] using h

lemma baseTent_peak (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m) :
    baseTent q m (1/(m*q:ℝ),1/(m*q:ℝ))=1 := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have he : (q:ℝ) • ((1/(m*q:ℝ)),(1/(m*q:ℝ)))=(1/(m:ℝ),1/(m:ℝ)) := by
    ext <;> dsimp <;> field_simp
  unfold baseTent
  rw [he]
  exact interiorTent_peak m (by omega)

/-- Continuity automatically supplies zero boundary values for a function
that vanishes outside a closed cell. -/
lemma continuous_zero_frontier {X : Type*} [TopologicalSpace X]
    (u : X → ℝ) (hu : Continuous u) (K : Set X)
    (hz : ∀ x, x ∉ K → u x=0) : ∀ x ∈ frontier K, u x=0 := by
  have hc : IsClosed {x | u x=0} := isClosed_eq hu continuous_const
  have hsub : closure Kᶜ ⊆ {x | u x=0} := closure_minimal (fun x hx => hz x hx) hc
  intro x hx
  rw [frontier_eq_closure_inter_closure] at hx
  exact hsub hx.2

/-- A free tent on an actual coarse triangle, already affine on P_(mq),
zero at every coarse vertex and boundary point, and visible on G_(mq). -/
theorem coarse_origin_tent (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m) :
    ∃ u : Point → ℝ, PiecewiseAffine (m*q) u ∧
      (∀ x, OnGrid q x → u x=0) ∧
      (∀ x, x ∉ triangle q 0 0 true → u x=0) ∧
      (∀ x ∈ frontier (triangle q 0 0 true), u x=0) ∧
      ∃ z, OnGrid (m*q) z ∧ u z=1 := by
  refine ⟨baseTent q m,baseTent_piecewiseAffine q m hq hm,
    baseTent_zero_grid q m hq hm,baseTent_outside q m hq hm,
    continuous_zero_frontier _ (baseTent_piecewiseAffine q m hq hm).1 _
      (baseTent_outside q m hq hm),
    (1/(m*q:ℝ),1/(m*q:ℝ)),?_,baseTent_peak q m hq hm⟩
  exact ⟨1,1,by simp [Nat.cast_mul]⟩

end Equivariant
