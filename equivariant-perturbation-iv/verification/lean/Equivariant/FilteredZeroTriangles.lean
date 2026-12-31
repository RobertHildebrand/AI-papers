import Equivariant.FilteredData
import Equivariant.CanonicalCongruence
import Equivariant.ThreeTriangleRelations

namespace Equivariant

lemma canonical_vertex_of_zero {u : Point → ℝ} (hz : Set.EqOn u 0 standardTriangle) :
    HasCanonicalVertex u := by
  left
  apply (canonical_origin_congr hz).mpr
  intro s t ht
  simp

/-- A triangle forced to zero stays zero after reconstruction. -/
theorem filtered_zero_profile (m : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (u v : Point → ℝ) (hFB : FilteredBoundary m s u v) (hP : PreservesCanonical u v)
    (hz : Set.EqOn u 0 standardTriangle) : Set.EqOn v 0 standardTriangle := by
  have hcu : CanonicalAtOrigin u := (canonical_origin_congr hz).mpr (by intro s t ht; simp)
  have hcv := hP.1 hcu
  have hb : ∀ t ∈ Set.Icc (0:ℝ) 1, boundaryTrace .bottom u t=0 :=
    fun t ht => hz ⟨ht.1,le_rfl,by simpa using ht.2⟩
  have hl : ∀ t ∈ Set.Icc (0:ℝ) 1, boundaryTrace .left u t=0 :=
    fun t ht => hz ⟨le_rfl,ht.1,by simpa using ht.2⟩
  have he := canonical_unique v 0 0 hcv (hFB.zero_trace hs .bottom hb) (hFB.zero_trace hs .left hl)
  intro x hx
  simpa only [fromBoundary,Pi.zero_apply,zero_add] using he hx

lemma FilteredData.zero_triangle {m q : ℕ} {s : ℝ} {u v : Point → ℝ}
    (H : FilteredData m q s u v) (hs : s ∈ Set.Icc (0:ℝ) 1) (i j : ℤ) (b : Bool)
    (hz : ∀ x ∈ triangle q i j b, u x=0) : ∀ x ∈ triangle q i j b, v x=0 := by
  have hzero : Set.EqOn (u ∘ trianglePoint q i j b) 0 standardTriangle :=
    fun x hx => hz _ (trianglePoint_mem q i j b x hx)
  have he := filtered_zero_profile m s hs _ _ (H.boundary i j b) (H.canonical i j b) hzero
  rintro x ⟨y,hy,rfl⟩
  exact he hy

theorem filtered_three_triangles (interval : ConvexDomainIntervalLemma)
    (m q : ℕ) (hq : 0 < q) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (i j k l a b : ℤ) (o p r : Bool)
    (hv : (FaceTriple.mk (.triangle i j o) (.triangle k l p) (.triangle a b r)).Valid q)
    (u v : Point → ℝ) (hu : Continuous u) (hz : ∀ x, OnGrid q x → u x=0)
    (H : FilteredData m q s u v)
    (hadd : ∀ x ∈ triangle q i j o, ∀ y ∈ triangle q k l p,
      x+y ∈ triangle q a b r → u x+u y=u (x+y)) :
    ∀ x ∈ triangle q i j o, ∀ y ∈ triangle q k l p,
      x+y ∈ triangle q a b r → v x+v y=v (x+y) := by
  obtain ⟨hI,hJ,hK⟩ := three_triangle_relation_zero interval q hq i j k l a b o p r hv u hu hz hadd
  intro x hx y hy hxy
  rw [H.zero_triangle hs i j o hI x hx,H.zero_triangle hs k l p hJ y hy,H.zero_triangle hs a b r hK (x+y) hxy]
  ring

end Equivariant
