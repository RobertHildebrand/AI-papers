import Equivariant.FilteredBoundary
import Equivariant.VertexMesh

namespace Equivariant

def ZeroTriangleVertices (u : Point → ℝ) : Prop := u (0,0)=0 ∧ u (1,0)=0 ∧ u (0,1)=0

def HasCanonicalVertex (u : Point → ℝ) : Prop :=
  CanonicalAtOrigin u ∨ CanonicalAtRight u ∨ CanonicalAtTop u

def PreservesCanonical (u v : Point → ℝ) : Prop :=
  (CanonicalAtOrigin u → CanonicalAtOrigin v) ∧
  (CanonicalAtRight u → CanonicalAtRight v) ∧ (CanonicalAtTop u → CanonicalAtTop v)

lemma comp_mirror_mirror (u : Point → ℝ) : (u ∘ mirrorPoint) ∘ mirrorPoint=u := by
  funext x
  simp only [Function.comp_apply,mirrorPoint_involution]

lemma comp_swap_swap (u : Point → ℝ) : (u ∘ swapPoint) ∘ swapPoint=u := rfl

lemma right_mirror (u : Point → ℝ) : CanonicalAtRight (u ∘ mirrorPoint) ↔ CanonicalAtOrigin u := by
  have h := origin_mirror (u ∘ mirrorPoint)
  rw [comp_mirror_mirror] at h
  exact h.symm

lemma top_swap (u : Point → ℝ) : CanonicalAtTop (u ∘ swapPoint) ↔ CanonicalAtRight u := by
  have h := right_swap (u ∘ swapPoint)
  rw [comp_swap_swap] at h
  exact h.symm

lemma PreservesCanonical.mirror {u v : Point → ℝ} (h : PreservesCanonical u v) :
    PreservesCanonical (u ∘ mirrorPoint) (v ∘ mirrorPoint) :=
  ⟨fun ho => (origin_mirror v).mpr (h.2.1 ((origin_mirror u).mp ho)),
   fun hr => (right_mirror v).mpr (h.1 ((right_mirror u).mp hr)),
   fun ht => (top_mirror v).mpr (h.2.2 ((top_mirror u).mp ht))⟩

lemma PreservesCanonical.swap {u v : Point → ℝ} (h : PreservesCanonical u v) :
    PreservesCanonical (u ∘ swapPoint) (v ∘ swapPoint) :=
  ⟨fun ho => (origin_swap v).mpr (h.1 ((origin_swap u).mp ho)),
   fun hr => (right_swap v).mpr (h.2.2 ((right_swap u).mp hr)),
   fun ht => (top_swap v).mpr (h.2.1 ((top_swap u).mp ht))⟩

/-- Reconstruction at the origin preserves every other canonical formula
that the original function satisfied. Two-separability reduces those extra
conditions to zero boundary traces, which the common filter preserves. -/
theorem filtered_origin_reconstruction (m : ℕ) (hm : 3 ≤ m) (s : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (u : Point → ℝ)
    (hu : ContinuousOn u standardTriangle) (hz : ZeroTriangleVertices u)
    (hcanon : CanonicalAtOrigin u) :
    ∃ v : Point → ℝ, PiecewiseAffineOn m standardTriangle v ∧
      FilteredBoundary m s u v ∧ PreservesCanonical u v := by
  let a := traceFilter m s (boundaryTrace .bottom u)
  let b := traceFilter m s (boundaryTrace .left u)
  let c := traceFilter m s (boundaryTrace .diagonal u)
  have ha := traceFilter_regular m hm s (boundaryTrace .bottom u)
  have hb := traceFilter_regular m hm s (boundaryTrace .left u)
  have hv : PiecewiseAffineOn m standardTriangle (fromBoundary a b) :=
    fromBoundary_piecewiseAffineOn m (by omega) a b ha.1.continuousOn hb.1.continuousOn ha.2.1 hb.2.1
  have hnew : CanonicalAtOrigin (fromBoundary a b) := fromBoundary_canonical a b ha.2.2.1 hb.2.2.1
  have hdiag : ∀ t ∈ Set.Icc (0:ℝ) 1,
      boundaryTrace .diagonal u t=boundaryTrace .bottom u (1-t)+boundaryTrace .left u t := by
    intro t ht
    exact hcanon (1-t) t ⟨by linarith [ht.2],ht.1,by linarith⟩
  have hmatch := (fromBoundary_matches a b c ha.2.2.1 hb.2.2.1).mpr
    (fun t _ => traceFilter_preserves_reflected_sum m s hs _ _ _ hdiag t)
  have hFB : FilteredBoundary m s u (fromBoundary a b) := by
    intro side t ht
    cases side
    · exact hmatch.1 t ht
    · exact hmatch.2.1 t ht
    · exact hmatch.2.2 t ht
  have hvertices := hFB.vertex_zero hm
  refine ⟨fromBoundary a b,hv,hFB,fun _ => hnew,?_,?_⟩
  · intro hr
    have hzero := ((two_separability u hu hz.2.1).mp ⟨hcanon,hr⟩).2
    have hzero' := hFB.zero_trace hs .bottom hzero
    exact ((two_separability _ hv.1 hvertices.2.1).mpr ⟨hnew,hzero'⟩).2
  · intro ht
    have hzero := ((origin_top_separability u hu hz.2.2).mp ⟨hcanon,ht⟩).2
    have hzero' := hFB.zero_trace hs .left hzero
    exact ((origin_top_separability _ hv.1 hvertices.2.2).mpr ⟨hnew,hzero'⟩).2

theorem filtered_right_reconstruction (m : ℕ) (hm : 3 ≤ m) (s : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (u : Point → ℝ)
    (hu : ContinuousOn u standardTriangle) (hz : ZeroTriangleVertices u)
    (hcanon : CanonicalAtRight u) :
    ∃ v : Point → ℝ, PiecewiseAffineOn m standardTriangle v ∧
      FilteredBoundary m s u v ∧ PreservesCanonical u v := by
  have huc : ContinuousOn (u ∘ mirrorPoint) standardTriangle :=
    hu.comp (by unfold mirrorPoint; fun_prop) (fun _ hx => mirrorPoint_mem hx)
  have huz : ZeroTriangleVertices (u ∘ mirrorPoint) := by
    simpa [ZeroTriangleVertices,mirrorPoint] using And.intro hz.2.1 (And.intro hz.1 hz.2.2)
  obtain ⟨v,hv,hFB,hpres⟩ := filtered_origin_reconstruction m hm s hs (u ∘ mirrorPoint)
    huc huz ((origin_mirror u).mpr hcanon)
  refine ⟨v ∘ mirrorPoint,piecewiseAffineOn_mirror m (by omega) v hv,?_,?_⟩
  · simpa only [comp_mirror_mirror] using hFB.mirror
  · simpa only [comp_mirror_mirror] using hpres.mirror

/-- Every triangle with at least one canonical vertex has a refined
reconstruction with filtered boundary data, preserving ALL of its original
canonical conditions. The choice of one vertex introduces no lost condition. -/
theorem filtered_canonical_reconstruction (m : ℕ) (hm : 3 ≤ m) (s : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (u : Point → ℝ)
    (hu : ContinuousOn u standardTriangle) (hz : ZeroTriangleVertices u)
    (hcanon : HasCanonicalVertex u) :
    ∃ v : Point → ℝ, PiecewiseAffineOn m standardTriangle v ∧
      FilteredBoundary m s u v ∧ PreservesCanonical u v := by
  rcases hcanon with h | h | h
  · exact filtered_origin_reconstruction m hm s hs u hu hz h
  · exact filtered_right_reconstruction m hm s hs u hu hz h
  · have huc : ContinuousOn (u ∘ swapPoint) standardTriangle :=
      hu.comp (by unfold swapPoint; fun_prop) (fun _ hx => swapPoint_mem hx)
    have huz : ZeroTriangleVertices (u ∘ swapPoint) := ⟨hz.1,hz.2.2,hz.2.1⟩
    obtain ⟨v,hv,hFB,hpres⟩ := filtered_right_reconstruction m hm s hs (u ∘ swapPoint)
      huc huz ((right_swap u).mpr h)
    refine ⟨v ∘ swapPoint,piecewiseAffineOn_swap m (by omega) v hv,?_,?_⟩
    · simpa only [comp_swap_swap] using hFB.swap
    · simpa only [comp_swap_swap] using hpres.swap

end Equivariant
