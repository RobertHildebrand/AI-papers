import Main
open Filter Topology Set
noncomputable section
namespace Slope
variable {V : Type} [NormedAddCommGroup V] {L : AddSubgroup V} {b : V} {π : V → ℝ}
def Extreme (L : AddSubgroup V) (b : V) (π : V → ℝ) :=
  Valid L b π ∧ ∀ u v, Valid L b u → Valid L b v →
    (∀ x, π x = (u x + v x) / 2) → u = π ∧ v = π

theorem extreme_of_facet (f : Facet L b π) : Extreme L b π := by
  refine ⟨f.1,?_⟩
  intro u v hu hv eq
  have e (l : List V) : cost π l = (cost u l + cost v l) / 2 := by
    induction l with
    | nil => simp
    | cons x l ih => simp only [consCost,ih,eq x]; ring
  constructor
  · apply f.2 u hu
    intro l t
    exact ⟨t.1,by linarith [hu.2 l t.1,hv.2 l t.1,e l,t.2]⟩
  · apply f.2 v hv
    intro l t
    exact ⟨t.1,by linarith [hu.2 l t.1,hv.2 l t.1,e l,t.2]⟩

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {ι : Type}

/-- A locally finite cover by full-dimensional closed convex cells suffices. -/
theorem kPlusOne (L : AddSubgroup V) (b : V) (π : V → ℝ)
    (dim : Module.finrank ℝ V = k)
    (m : MinimalValid L b π) (gen : Genuine π)
    (C : ι → Set V) (g : ι → V →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (cover : ∀ x, ∃ i, x ∈ C i) (lf : LocallyFinite C)
    (closed : ∀ i, IsClosed (C i)) (cv : ∀ i, Convex ℝ (C i))
    (full : ∀ i, (interior (C i)).Nonempty)
    (aff : ∀ i, ∀ x ∈ C i, π x = g i x + c i)
    (finite : (range g).Finite) (few : (range g).ncard ≤ k+1) :
    (range g).ncard = k+1 ∧ Facet L b π ∧ Extreme L b π := by
  classical
  let := finite.fintype
  obtain ⟨i0,_⟩ := cover 0
  let : Nonempty (range g) := ⟨⟨g i0,i0,rfl⟩⟩
  have le : Fintype.card (range g) ≤ Fintype.card (Idx k) := by
    simpa [Idx,Set.fintypeCard_eq_ncard] using few
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le le
  let r := Function.invFun emb
  have onto : Function.Surjective r := Function.invFun_surjective emb.injective
  let G : Forms V k := fun j => (r j).val
  have rg : range G = range g := by
    ext a
    constructor
    · rintro ⟨j,rfl⟩; exact (r j).property
    · intro ha
      obtain ⟨j,hj⟩ := onto ⟨a,ha⟩
      exact ⟨j,congrArg Subtype.val hj⟩
  have p : Pieces π G := by
    constructor
    · intro j
      obtain ⟨i,hi⟩ := (r j).property
      obtain ⟨x,hx⟩ := full i
      refine ⟨x,?_⟩
      have shift : Tendsto (fun h => x+h) (𝓝 0) (𝓝 x) := by
        simpa [Pi.add_def] using (continuous_const.add continuous_id : Continuous (fun h : V => x+h)).tendsto 0
      filter_upwards [shift.eventually (isOpen_interior.eventually_mem hx)] with h hh
      rw [aff i _ (interior_subset hh),aff i _ (interior_subset hx),map_add,
        show G j = g i from hi.symm]; ring
    · intro x
      obtain ⟨t,ht,fin⟩ := lf x
      have E : ∀ᶠ y in 𝓝 x, ∀ i ∈ {i | (C i ∩ t).Nonempty}, y ∈ C i → x ∈ C i := by
        apply (eventually_all_finite fin).mpr
        intro i _
        by_cases h : x ∈ C i
        · exact Eventually.of_forall fun _ _ => h
        exact ((closed i).isOpen_compl.eventually_mem h).mono fun _ ne mem => (ne mem).elim
      filter_upwards [ht,E] with y hy ey
      obtain ⟨i,hi⟩ := cover y
      obtain ⟨j,hj⟩ := show g i ∈ range G by rw [rg]; exact mem_range_self i
      refine ⟨j,interior (C i),c i,isOpen_interior,(cv i).interior,?_⟩
      rw [(cv i).closure_interior_eq_closure_of_nonempty_interior (full i),
        (closed i).closure_eq,hj]
      exact ⟨ey i ⟨y,hi,hy⟩ hi,hi,aff i⟩
  have f := slope_facet dim p gen m
  refine ⟨?_,f,extreme_of_facet f⟩
  rw [← rg,ncard_range_of_injective (distinct dim p gen m),Nat.card_eq_fintype_card]
  simp [Idx]

#print axioms kPlusOne
end Slope
