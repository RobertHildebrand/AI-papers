import Equivariant.EdgeParameters

namespace Equivariant

noncomputable def edgePoint (q : ℕ) (i j : ℤ) (d : EdgeDirection) (t : ℝ) : Point :=
  ((i:ℝ)/q,(j:ℝ)/q)+(t/q) • edgeVector d

lemma edgePoint_continuous (q : ℕ) (i j : ℤ) (d : EdgeDirection) :
    Continuous (edgePoint q i j d) := by
  unfold edgePoint
  fun_prop

lemma edgePoint_mem (q : ℕ) (i j : ℤ) (d : EdgeDirection)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    edgePoint q i j d t ∈ (GridFace.edge i j d).carrier q := ⟨t,ht,rfl⟩

lemma edgePoint_endpoints (q : ℕ) (i j : ℤ) (d : EdgeDirection) :
    OnGrid q (edgePoint q i j d 0) ∧ OnGrid q (edgePoint q i j d 1) := by
  constructor
  · refine ⟨i,j,?_⟩
    simp [edgePoint]
  · cases d
    · refine ⟨i+1,j,?_⟩
      ext <;> simp [edgePoint,edgeVector] <;> ring
    · refine ⟨i,j+1,?_⟩
      ext <;> simp [edgePoint,edgeVector] <;> ring
    · refine ⟨i+1,j-1,?_⟩
      ext <;> simp [edgePoint,edgeVector] <;> ring

lemma edgePoint_injective (q : ℕ) (hq : 0 < q) (i j : ℤ) (d : EdgeDirection) :
    Function.Injective (edgePoint q i j d) := by
  intro s t h
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hs : (s/q) • edgeVector d=(t/q) • edgeVector d := add_left_cancel h
  cases d
  · have he := congrArg Prod.fst hs
    simpa [edgeVector,hq0,div_left_inj'] using he
  · have he := congrArg Prod.snd hs
    simpa [edgeVector,hq0,div_left_inj'] using he
  · have he := congrArg Prod.fst hs
    simpa [edgeVector,hq0,div_left_inj'] using he

/-- Scaling the original spatial equation by q leaves integral offsets. -/
lemma edge_spatial_coordinates (q : ℕ) (hq : 0 < q)
    (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (d e f : EdgeDirection) (s t u : ℝ) :
    edgePoint q i₁ j₁ d s+edgePoint q i₂ j₂ e t=edgePoint q i₃ j₃ f u ↔
    s • edgeVector d+t • edgeVector e=u • edgeVector f+
      (((i₃:ℝ)-i₁-i₂),((j₃:ℝ)-j₁-j₂)) := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  simp only [edgePoint,Prod.ext_iff,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor
  all_goals field_simp at *
  all_goals nlinarith

/-- The parameter reduction for an actual valid coarse-grid relation on
three differently directed edges. No geometric projection premise is left
unproved beyond the defining validity of the original relation. -/
theorem valid_distinct_edge_parameters (q : ℕ) (hq : 0 < q)
    (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (d e f : EdgeDirection)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hv : (FaceTriple.mk (.edge i₁ j₁ d) (.edge i₂ j₂ e) (.edge i₃ j₃ f)).Valid q) :
    ∃ r₁ r₂ : Bool, ∀ s t u : ℝ,
      edgePoint q i₁ j₁ d s+edgePoint q i₂ j₂ e t=edgePoint q i₃ j₃ f u ↔
        t=edgeParameter r₁ s ∧ u=edgeParameter r₂ s := by
  have hvalid : ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ t ∈ Set.Icc (0:ℝ) 1,
      ∃ u ∈ Set.Icc (0:ℝ) 1,
      s • edgeVector d+t • edgeVector e=u • edgeVector f+
        (((i₃:ℝ)-i₁-i₂),((j₃:ℝ)-j₁-j₂)) := by
    intro s hs
    obtain ⟨y,⟨t,ht,rfl⟩,u,hu,he⟩ := hv.1 _ (edgePoint_mem q i₁ j₁ d s hs)
    exact ⟨t,ht,u,hu,(edge_spatial_coordinates q hq _ _ _ _ _ _ d e f s t u).mp he.symm⟩
  obtain ⟨r₁,r₂,hr⟩ := distinct_edge_parameters d e f hde hdf hef _ hvalid
  exact ⟨r₁,r₂,fun s t u => (edge_spatial_coordinates q hq _ _ _ _ _ _ d e f s t u).trans (hr s t u)⟩

end Equivariant
