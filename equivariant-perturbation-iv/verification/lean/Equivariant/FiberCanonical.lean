import Equivariant.EdgeTriangleReduction
import Equivariant.BoundaryReconstruction

namespace Equivariant

def FiberCanonical (d : EdgeDirection) (u : Point → ℝ) : Prop :=
  match d with
  | .horizontal | .vertical => CanonicalAtOrigin u
  | .diagonal => CanonicalAtRight u

def ParallelBoundaryZero (d : EdgeDirection) (u : Point → ℝ) : Prop :=
  match d with
  | .horizontal => ∀ t ∈ Set.Icc (0:ℝ) 1, u (t,0)=0
  | .vertical => ∀ t ∈ Set.Icc (0:ℝ) 1, u (0,t)=0
  | .diagonal => ∀ t ∈ Set.Icc (0:ℝ) 1, u (1-t,t)=0

lemma unit_fibers_iff_profile (d : EdgeDirection) (u : Point → ℝ) :
    ParallelFibers d standardTriangle u ↔
      ∀ x ∈ standardTriangle, u x=u (unitTransverse d (edgeNormal d x)) := by
  constructor
  · intro h x hx
    exact h x hx _ (unitTransverse_mem d _ (unit_normal_range d x hx))
      (unitTransverse_normal d _).symm
  · intro h x hx y hy hxy
    rw [h x hx,h y hy,hxy]

/-- In every direction, fiber constancy is precisely one canonical
reconstruction formula together with a zero parallel boundary edge. -/
theorem parallel_fibers_canonical (d : EdgeDirection) (u : Point → ℝ)
    (h0 : u (0,0)=0) (h1 : u (1,0)=0) :
    ParallelFibers d standardTriangle u ↔ FiberCanonical d u ∧ ParallelBoundaryZero d u := by
  rw [unit_fibers_iff_profile]
  cases d
  · change (∀ x ∈ standardTriangle, u x=u (0,x.2)) ↔
      CanonicalAtOrigin u ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, u (t,0)=0
    constructor
    · intro h
      exact (horizontal_fibers_iff u h0).mp (fun s t ht => h (s,t) ht)
    · intro h x hx
      exact (horizontal_fibers_iff u h0).mpr h x.1 x.2 hx
  · change (∀ x ∈ standardTriangle, u x=u (x.1,0)) ↔
      CanonicalAtOrigin u ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, u (0,t)=0
    constructor
    · intro h
      have hz : ∀ t ∈ Set.Icc (0:ℝ) 1, u (0,t)=0 := by
        intro t ht
        exact (h (0,t) ⟨le_rfl,ht.1,by simpa using ht.2⟩).trans h0
      refine ⟨?_,hz⟩
      intro s t hst
      rw [h (s,t) hst,hz t ⟨hst.2.1,by linarith [hst.1,hst.2.2]⟩,add_zero]
    · rintro ⟨h,hz⟩ x hx
      rw [h x.1 x.2 hx,hz x.2 ⟨hx.2.1,by linarith [hx.1,hx.2.2]⟩,add_zero]
  · change (∀ x ∈ standardTriangle, u x=u (x.1+x.2,0)) ↔
      CanonicalAtRight u ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, u (1-t,t)=0
    constructor
    · intro h
      have hz : ∀ t ∈ Set.Icc (0:ℝ) 1, u (1-t,t)=0 := by
        intro t ht
        have he := h (1-t,t) ⟨by linarith [ht.2],ht.1,by linarith⟩
        simpa only [sub_add_cancel,h1] using he
      refine ⟨?_,hz⟩
      intro s t hst
      rw [h (s,t) hst,hz t ⟨hst.2.1,by linarith [hst.1,hst.2.2]⟩,add_zero]
    · rintro ⟨h,hz⟩ x hx
      rw [h x.1 x.2 hx,hz x.2 ⟨hx.2.1,by linarith [hx.1,hx.2.2]⟩,add_zero]

lemma trianglePoint_normal_eq_iff (q : ℕ) (hq : 0 < q) (i j : ℤ) (b : Bool)
    (d : EdgeDirection) (x y : Point) :
    edgeNormal d (trianglePoint q i j b x)=edgeNormal d (trianglePoint q i j b y) ↔
      edgeNormal d x=edgeNormal d y := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  rw [trianglePoint_normal,trianglePoint_normal,div_left_inj' hq0]
  cases b <;> simp [orientationSign]

lemma parallel_fibers_trianglePoint (q : ℕ) (hq : 0 < q) (i j : ℤ) (b : Bool)
    (d : EdgeDirection) (u : Point → ℝ) :
    ParallelFibers d (triangle q i j b) u ↔
      ParallelFibers d standardTriangle (u ∘ trianglePoint q i j b) := by
  constructor
  · intro h x hx y hy hxy
    exact h _ (trianglePoint_mem q i j b x hx) _ (trianglePoint_mem q i j b y hy)
      ((trianglePoint_normal_eq_iff q hq i j b d x y).mpr hxy)
  · intro h x hx y hy hxy
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    exact h x hx y hy ((trianglePoint_normal_eq_iff q hq i j b d x y).mp hxy)

/-- The fiber condition on an actual triangle reduces to the canonical
and zero-edge constraints used in the elimination step. -/
theorem grid_triangle_fibers_canonical (q : ℕ) (hq : 0 < q) (i j : ℤ) (b : Bool)
    (d : EdgeDirection) (u : Point → ℝ) (hz : ∀ x, OnGrid q x → u x=0) :
    ParallelFibers d (triangle q i j b) u ↔
      FiberCanonical d (u ∘ trianglePoint q i j b) ∧
      ParallelBoundaryZero d (u ∘ trianglePoint q i j b) := by
  rw [parallel_fibers_trianglePoint q hq]
  apply parallel_fibers_canonical
  · apply hz
    exact ⟨i,j,by simp [trianglePoint]⟩
  · apply hz
    cases b
    · exact ⟨i-1,j,by simp [trianglePoint,orientationSign,sub_eq_add_neg]⟩
    · exact ⟨i+1,j,by simp [trianglePoint,orientationSign,sub_eq_add_neg]⟩

end Equivariant
