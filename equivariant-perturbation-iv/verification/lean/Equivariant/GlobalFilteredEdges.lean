import Equivariant.FilteredTriangleAgreement

namespace Equivariant

def GlobalFilteredEdges (m q : ℕ) (s : ℝ) (u v : Point → ℝ) : Prop :=
  ∀ i j d t, t ∈ Set.Icc (0:ℝ) 1 →
    v (edgePoint q i j d t)=traceFilter m s (u ∘ edgePoint q i j d) t

/-- Matching the three sides of every triangle filters every coarse edge,
including the diagonal orientation used by the face-system definitions. -/
theorem global_filtered_edges_of_boundary (m q : ℕ) (s : ℝ) (u v : Point → ℝ)
    (hFB : ∀ n : TriangleIndex, FilteredBoundary m s (u ∘ trianglePoint q n.1.1 n.1.2 n.2)
      (v ∘ trianglePoint q n.1.1 n.1.2 n.2)) : GlobalFilteredEdges m q s u v := by
  intro i j d t ht
  cases d
  · have hc : ∀ t, trianglePoint q i j true (sidePoint .bottom t)=edgePoint q i j .horizontal (edgeParameter false t) := by
      intro t
      ext <;> simp [trianglePoint,sidePoint,orientationSign,edgePoint,edgeVector,edgeParameter] <;> ring
    have h := filtered_boundary_edge_value m q s i j i j true u v .bottom .horizontal false hc (hFB ((i,j),true)) t ht
    simpa [hc,edgeParameter] using h
  · have hc : ∀ t, trianglePoint q i j true (sidePoint .left t)=edgePoint q i j .vertical (edgeParameter false t) := by
      intro t
      ext <;> simp [trianglePoint,sidePoint,orientationSign,edgePoint,edgeVector,edgeParameter] <;> ring
    have h := filtered_boundary_edge_value m q s i j i j true u v .left .vertical false hc (hFB ((i,j),true)) t ht
    simpa [hc,edgeParameter] using h
  · have hc : ∀ t, trianglePoint q i (j-1) true (sidePoint .diagonal t)=edgePoint q i j .diagonal (edgeParameter true t) := by
      intro t
      ext <;> simp [trianglePoint,sidePoint,orientationSign,edgePoint,edgeVector,edgeParameter] <;> ring
    have h := filtered_boundary_edge_value m q s i (j-1) i j true u v .diagonal .diagonal true hc
      (hFB ((i,j-1),true)) (edgeParameter true t) (edgeParameter_mem true ht)
    simpa only [hc,edgeParameter_involution] using h

lemma GlobalFilteredEdges.oriented {m q : ℕ} {s : ℝ} {u v : Point → ℝ}
    (h : GlobalFilteredEdges m q s u v) (i j : ℤ) (d : EdgeDirection) (r : Bool)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    v (edgePoint q i j d (edgeParameter r t))=
      traceFilter m s ((u ∘ edgePoint q i j d) ∘ edgeParameter r) t := by
  rw [traceFilter_orientation]
  exact h i j d _ (edgeParameter_mem r ht)

lemma GlobalFilteredEdges.zero_edge {m q : ℕ} {s : ℝ} {u v : Point → ℝ}
    (h : GlobalFilteredEdges m q s u v) (hs : s ∈ Set.Icc (0:ℝ) 1) (i j : ℤ) (d : EdgeDirection)
    (hz : ∀ x ∈ (GridFace.edge i j d).carrier q, u x=0) :
    ∀ x ∈ (GridFace.edge i j d).carrier q, v x=0 := by
  rintro x ⟨t,ht,rfl⟩
  change v (edgePoint q i j d t)=0
  rw [h i j d t ht]
  have he : traceFilter m s (u ∘ edgePoint q i j d)=0 := by
    have he' := traceFilter_congr m s hs (u ∘ edgePoint q i j d) 0
      (fun t ht => hz _ (edgePoint_mem q i j d t ht))
    simpa using he'
  rw [he]
  rfl

end Equivariant
