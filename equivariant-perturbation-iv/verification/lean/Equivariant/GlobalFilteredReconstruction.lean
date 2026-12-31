import Equivariant.FilteredPeriodicity
import Equivariant.LocalFilteredWitness

namespace Equivariant

/-- A periodic source with a canonical formula on each triangle admits a
periodic refined reconstruction. The theorem discharges overlap agreement,
continuity, periodicity, and all coarse grid zeros. Face equations remain a
separate obligation. -/
theorem global_filtered_reconstruction (m q : ℕ) (hm : 3 ≤ m) (hq : 0 < q)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (u : Point → ℝ)
    (hu : Continuous u) (hperiod : Periodic u) (hz : ∀ x, OnGrid q x → u x=0)
    (hcanon : ∀ n : TriangleIndex, HasCanonicalVertex (u ∘ trianglePoint q n.1.1 n.1.2 n.2)) :
    ∃ g : Point → ℝ, PiecewiseAffine (m*q) g ∧ Periodic g ∧
      (∀ x, OnGrid q x → g x=0) ∧
      (∀ n : TriangleIndex, FilteredBoundary m s (u ∘ trianglePoint q n.1.1 n.1.2 n.2)
        (g ∘ trianglePoint q n.1.1 n.1.2 n.2)) ∧
      (∀ n : TriangleIndex, PreservesCanonical (u ∘ trianglePoint q n.1.1 n.1.2 n.2)
        (g ∘ trianglePoint q n.1.1 n.1.2 n.2)) := by
  have hex (n : TriangleIndex) := local_filtered_reconstruction m q hm hq s hs
    n.1.1 n.1.2 n.2 u hu.continuousOn hz (hcanon n)
  choose f hlocal hFB hP hzero using hex
  obtain ⟨g,hg,hmatch,_⟩ := filtered_triangle_gluing m q hm hq s u f hlocal hFB
  have hp : Periodic g := triangle_gluing_periodic q hq f g hmatch
    (filtered_triangle_periodic_assignment m q hq s u hperiod f hcanon hFB hP)
  have he (n : TriangleIndex) : Set.EqOn (f n ∘ trianglePoint q n.1.1 n.1.2 n.2)
      (g ∘ trianglePoint q n.1.1 n.1.2 n.2) standardTriangle := by
    intro x hx
    exact (hmatch n (trianglePoint_mem q n.1.1 n.1.2 n.2 x hx)).symm
  refine ⟨g,hg,hp,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,j,b,hT⟩ := triangle_cover q hq x
    rw [hmatch ((i,j),b) hT]
    exact hzero ((i,j),b) x hT hx
  · intro n side t ht
    rw [←boundaryTrace_congr (he n) side ht]
    exact hFB n side t ht
  · intro n
    exact ⟨fun ho => (canonical_origin_congr (he n)).mp ((hP n).1 ho),
      fun hr => (canonical_right_congr (he n)).mp ((hP n).2.1 hr),
      fun ht => (canonical_top_congr (he n)).mp ((hP n).2.2 ht)⟩

/-- If a boundary sample of the source is nonzero, the global reconstruction
is detected by an actual refined grid node. -/
theorem global_filtered_detected (m q : ℕ) (hm : 3 ≤ m) (hq : 0 < q)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (u : Point → ℝ)
    (hu : Continuous u) (hperiod : Periodic u) (hz : ∀ x, OnGrid q x → u x=0)
    (hcanon : ∀ n : TriangleIndex, HasCanonicalVertex (u ∘ trianglePoint q n.1.1 n.1.2 n.2))
    (n : TriangleIndex) (side : TriangleSide)
    (hn : u (trianglePoint q n.1.1 n.1.2 n.2 (sidePoint side s)) ≠ 0) :
    ∃ g : Point → ℝ, PiecewiseAffine (m*q) g ∧ Periodic g ∧
      (∀ x, OnGrid q x → g x=0) ∧
      (∀ n : TriangleIndex, FilteredBoundary m s (u ∘ trianglePoint q n.1.1 n.1.2 n.2)
        (g ∘ trianglePoint q n.1.1 n.1.2 n.2)) ∧
      (∀ n : TriangleIndex, PreservesCanonical (u ∘ trianglePoint q n.1.1 n.1.2 n.2)
        (g ∘ trianglePoint q n.1.1 n.1.2 n.2)) ∧
      ∃ z, OnGrid (m*q) z ∧ g z ≠ 0 := by
  obtain ⟨g,hg,hp,hz',hFB,hP⟩ := global_filtered_reconstruction m q hm hq s hs u hu hperiod hz hcanon
  obtain ⟨z,_,hgrid,hne⟩ := local_filtered_detection m q hm hq s n.1.1 n.1.2 n.2 u g (hFB n) side hn
  exact ⟨g,hg,hp,hz',hFB,hP,z,hgrid,hne⟩

end Equivariant
