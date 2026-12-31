import Equivariant.FilteredUniqueness

namespace Equivariant

lemma canonical_origin_congr {u v : Point → ℝ} (h : Set.EqOn u v standardTriangle) :
    CanonicalAtOrigin u ↔ CanonicalAtOrigin v := by
  have forward : ∀ {a b : Point → ℝ}, Set.EqOn a b standardTriangle →
      CanonicalAtOrigin a → CanonicalAtOrigin b := by
    intro a b hab ha s t hst
    have hs : (s,0) ∈ standardTriangle := ⟨hst.1,le_rfl,by linarith [hst.2.1,hst.2.2]⟩
    have ht : (0,t) ∈ standardTriangle := ⟨le_rfl,hst.2.1,by linarith [hst.1,hst.2.2]⟩
    rw [←hab hst,←hab hs,←hab ht]
    exact ha s t hst
  exact ⟨forward h,forward h.symm⟩

lemma canonical_right_congr {u v : Point → ℝ} (h : Set.EqOn u v standardTriangle) :
    CanonicalAtRight u ↔ CanonicalAtRight v := by
  rw [←origin_mirror u,←origin_mirror v]
  exact canonical_origin_congr (fun _ hx => h (mirrorPoint_mem hx))

lemma canonical_top_congr {u v : Point → ℝ} (h : Set.EqOn u v standardTriangle) :
    CanonicalAtTop u ↔ CanonicalAtTop v := by
  rw [←right_swap u,←right_swap v]
  exact canonical_right_congr (fun _ hx => h (swapPoint_mem hx))

lemma PreservesCanonical.congr_source {u v w : Point → ℝ}
    (h : PreservesCanonical u w) (he : Set.EqOn u v standardTriangle) : PreservesCanonical v w :=
  ⟨fun ho => h.1 ((canonical_origin_congr he).mpr ho),
   fun hr => h.2.1 ((canonical_right_congr he).mpr hr),
   fun ht => h.2.2 ((canonical_top_congr he).mpr ht)⟩

lemma boundaryTrace_congr {u v : Point → ℝ} (h : Set.EqOn u v standardTriangle)
    (side : TriangleSide) : Set.EqOn (boundaryTrace side u) (boundaryTrace side v) (Set.Icc 0 1) := by
  intro t ht
  cases side
  · exact h ⟨ht.1,le_rfl,by simpa using ht.2⟩
  · exact h ⟨le_rfl,ht.1,by simpa using ht.2⟩
  · exact h ⟨by linarith [ht.2],ht.1,by linarith⟩

lemma FilteredBoundary.congr_source {m : ℕ} {s : ℝ} {u v w : Point → ℝ}
    (h : FilteredBoundary m s u w) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (he : Set.EqOn u v standardTriangle) : FilteredBoundary m s v w := by
  intro side t ht
  rw [h side t ht,traceFilter_congr m s hs _ _ (boundaryTrace_congr he side)]

/-- Reconstruction depends only on the original values on the triangle,
not on how a local profile was defined away from its domain. -/
theorem filtered_canonical_congr {m : ℕ} {s : ℝ} {u v a b : Point → ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hu : HasCanonicalVertex u)
    (he : Set.EqOn u v standardTriangle)
    (ha : FilteredBoundary m s u a) (pa : PreservesCanonical u a)
    (hb : FilteredBoundary m s v b) (pb : PreservesCanonical v b) :
    Set.EqOn a b standardTriangle :=
  filtered_canonical_unique hu ha (hb.congr_source hs he.symm) pa (pb.congr_source he.symm)

end Equivariant
