import Equivariant.FilteredFaceRelations
import Equivariant.ConstrainedCanonical
import Equivariant.GlobalFilteredReconstruction
import Equivariant.CanonicalDetection

namespace Equivariant

lemma edgePoint_refined_sample (m q : ℕ) (hm : 0 < m) (hq : 0 < q)
    (i j : ℤ) (d : EdgeDirection) : OnGrid (m*q) (edgePoint q i j d (1/(m:ℝ))) := by
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  cases d
  · refine ⟨(m:ℤ)*i+1,(m:ℤ)*j,?_⟩
    ext <;> simp [edgePoint,edgeVector] <;> field_simp <;> ring
  · refine ⟨(m:ℤ)*i,(m:ℤ)*j+1,?_⟩
    ext <;> simp [edgePoint,edgeVector] <;> field_simp <;> ring
  · refine ⟨(m:ℤ)*i+1,(m:ℤ)*j-1,?_⟩
    ext <;> simp [edgePoint,edgeVector] <;> field_simp <;> ring

/-- The nonzero-edge branch on a fully constrained collection of
components: reconstruction satisfies the actual face equations and has
an explicit nonzero refined-grid sample. -/
theorem constrained_nonzero_edge_witness (interval : ConvexDomainIntervalLemma)
    (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m) (S : FaceSystem q) (u : Point → ℝ)
    (hu : S.Solution u)
    (hmarked : ∀ i, ∃ j, Relation.EqvGen (TriangleAdjacency S) i j ∧ ConstrainedTriangle S j)
    (hedge : ¬ZeroCoarseEdges q u) :
    ∃ v : Point → ℝ, S.Solution v ∧ PiecewiseAffine (m*q) v ∧
      ∃ z, OnGrid (m*q) z ∧ v z ≠ 0 := by
  classical
  have hcanon := all_components_canonical interval q hq S u hu hmarked
  unfold ZeroCoarseEdges at hedge
  push_neg at hedge
  obtain ⟨i,j,d,x,hx,hn⟩ := hedge
  obtain ⟨s,hs,rfl⟩ := hx
  change u (edgePoint q i j d s) ≠ 0 at hn
  obtain ⟨v,hv,hp,hz,hFB,hP⟩ := global_filtered_reconstruction m q hm hq s hs u hu.1 hu.2.1 hu.2.2.1 hcanon
  have H : FilteredData m q s u v := ⟨fun i j b => hFB ((i,j),b),fun i j b => hP ((i,j),b)⟩
  have hvsol := filtered_face_system_solution interval m q hm hq s hs S u v hu hv.1 hp hz H
    (fun i j b => hcanon ((i,j),b))
  have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm
  have ht : 1/(m:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,by apply (div_le_one (by linarith)).mpr; linarith⟩
  refine ⟨v,hvsol,hv,edgePoint q i j d (1/(m:ℝ)),edgePoint_refined_sample m q (by omega) hq i j d,?_⟩
  rw [H.edges i j d _ ht,(traceFilter_samples m hm s (u ∘ edgePoint q i j d)).1]
  exact hn

/-- The full finite-witness theorem for arbitrary finite valid face
systems. The published convex-domain interval lemma is the sole external
mathematical hypothesis; reconstruction and its complete assembly are
proved here. -/
theorem finite_witness (interval : ConvexDomainIntervalLemma) : FiniteWitnessStatement := by
  classical
  intro q m hq hm S
  constructor
  · rintro ⟨u,hu,hnonzero⟩
    by_cases hfree : ∃ i, ∀ j, Relation.EqvGen (TriangleAdjacency S) i j → ¬ConstrainedTriangle S j
    · obtain ⟨i,hi⟩ := hfree
      exact unmarked_component_witness q m hq hm S i hi
    have hmarked : ∀ i, ∃ j, Relation.EqvGen (TriangleAdjacency S) i j ∧ ConstrainedTriangle S j := by
      push_neg at hfree
      exact hfree
    have hedge : ¬ZeroCoarseEdges q u := by
      intro hedge
      have hzero := canonical_zero_of_zero_edges q hq u
        (all_components_canonical interval q hq S u hu hmarked) hedge
      obtain ⟨x,hx⟩ := hnonzero
      exact hx (hzero x)
    exact constrained_nonzero_edge_witness interval q m hq hm S u hu hmarked hedge
  · exact witness_implies_nonzero S

end Equivariant
