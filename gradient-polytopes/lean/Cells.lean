import Distance
open Filter Topology Set
noncomputable section
namespace Slope
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : V → ℝ} {k : ℕ} {g : Forms V k}
omit [FiniteDimensional ℝ V] in
theorem weakMax {s : Set V} {p : V →ₗ[ℝ] ℝ} {z : V}
    (hz : z ∈ interior s) (mx : ∀ u ∈ s, p u ≤ p z) : p = 0 := by
  have le (v : V) : p v ≤ 0 := by
    have shift : Tendsto (fun n => z + divN n v) atTop (𝓝 z) := by
      simpa using (tendsto_const_nhds (x := z)).add (small v)
    obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (shift.eventually (mem_interior_iff_mem_nhds.mp hz : s ∈ 𝓝 z))).exists
    have a := mx _ h
    rw [map_add,divN,map_smul,smul_eq_mul] at a
    exact nonpos_of_mul_nonpos_right (by linarith : (n:ℝ)⁻¹ * p v ≤ 0) (by positivity)
  ext x; have a := le (-x); rw [map_neg] at a
  exact le_antisymm (le x) (neg_nonpos.mp a)

theorem splitCell {s : Set V} (cv : Convex ℝ s) (ne : (interior s).Nonempty)
    {x y : V} (hx : x ∈ s) (hy : y ∈ s) (p : V →ₗ[ℝ] ℝ) :
    ∃ t ⊆ s, Convex ℝ t ∧ (interior t).Nonempty ∧ x ∈ t ∧ y ∈ t ∧
      ∀ z ∈ interior t, p (z-x) = 0 → p = 0 := by
  have cut (q : V →ₗ[ℝ] ℝ) (qy : q y ≤ q x) (z : V) (hz : z ∈ interior s)
      (lt : q z < q x) :
      ∃ t ⊆ s, Convex ℝ t ∧ (interior t).Nonempty ∧ x ∈ t ∧ y ∈ t ∧
      ∀ u ∈ interior t, q (u-x) = 0 → q = 0 := by
    refine ⟨s ∩ {u | q u ≤ q x},inter_subset_left,cv.inter
      (convex_halfSpace_le q.isLinear _),?_,⟨hx,le_refl (q x)⟩,⟨hy,qy⟩,?_⟩
    · rw [interior_inter]
      exact ⟨z,hz,mem_interior_iff_mem_nhds.mpr
        (((q.continuous_of_finiteDimensional.tendsto z).eventually (gt_mem_nhds lt)).mono
        fun _ h => le_of_lt h)⟩
    · intro u hu e
      rw [map_sub,sub_eq_zero] at e
      exact weakMax hu fun a ha => ha.2.trans e.ge
  by_cases h : ∀ z ∈ s, p z ≤ p x
  · refine ⟨s,Subset.rfl,cv,ne,hx,hy,?_⟩
    intro u hu e; rw [map_sub,sub_eq_zero] at e
    exact weakMax hu fun a ha => (h a ha).trans e.ge
  by_cases j : ∀ z ∈ s, p x ≤ p z
  · refine ⟨s,Subset.rfl,cv,ne,hx,hy,?_⟩
    intro u hu e; rw [map_sub,sub_eq_zero] at e
    have r : -p = 0 := weakMax hu fun a ha => by
      simp only [LinearMap.neg_apply,neg_le_neg_iff]; exact e.le.trans (j a ha)
    exact neg_eq_zero.mp r
  push Not at h j
  obtain ⟨v,hv,ev⟩ := h
  obtain ⟨w,hw,ew⟩ := j
  have cl := cv.closure_interior_eq_closure_of_nonempty_interior ne
  have ct := p.continuous_of_finiteDimensional
  rcases le_total (p y) (p x) with e|e
  · obtain ⟨z,lt,hz⟩ := mem_closure_iff_nhds.mp
      (show w ∈ closure (interior s) by rw [cl]; exact subset_closure hw) _
        ((ct.tendsto w).eventually (gt_mem_nhds ew))
    exact cut p e z hz lt
  obtain ⟨z,lt,hz⟩ := mem_closure_iff_nhds.mp
    (show v ∈ closure (interior s) by rw [cl]; exact subset_closure hv) _
      ((ct.tendsto v).eventually (lt_mem_nhds ev))
  simpa only [LinearMap.neg_apply,neg_eq_zero] using cut (-p) (by simpa using e) z hz (by simpa using (show p x < p z from lt))

theorem chamber {s : Set V} (cv : Convex ℝ s) (ne : (interior s).Nonempty)
    {x y : V} (hx : x ∈ s) (hy : y ∈ s) (B : Set (V →ₗ[ℝ] ℝ)) (fin : B.Finite) :
    ∃ t ⊆ s, Convex ℝ t ∧ (interior t).Nonempty ∧ x ∈ t ∧ y ∈ t ∧
      ∀ p ∈ B, ∀ z ∈ interior t, p (z-x) = 0 → p = 0 := by
  induction B,fin using Set.Finite.induction_on with
  | empty => exact ⟨s,Subset.rfl,cv,ne,hx,hy,by simp⟩
  | @insert p B _ _ ih =>
    obtain ⟨u,us,cu,nu,xu,yu,a⟩ := ih
    obtain ⟨t,tu,ct,nt,xt,yt,b⟩ := splitCell cu nu xu yu p
    refine ⟨t,tu.trans us,ct,nt,xt,yt,?_⟩
    rintro q (rfl|h) z hz
    · exact b z hz
    exact a q h z (interior_mono tu hz)

theorem piecesOfTemplates (tp : Templates f (range g)) (r : range g ⊆ grads f) :
    Pieces f g := by
  have cf := tp.cont (finite_range _)
  refine ⟨fun i => r (mem_range_self i),?_⟩
  intro x
  obtain ⟨ε,e,sub⟩ := Metric.mem_nhds_iff.mp (tp x)
  let s := Metric.ball x ε
  have hx : x ∈ s := Metric.mem_ball_self e
  filter_upwards [Metric.ball_mem_nhds x e] with y hy
  let diff := fun ij : Idx k × Idx k => g ij.1 - g ij.2
  obtain ⟨t,ts,cv,ne,xt,yt,sep⟩ := chamber (convex_ball x ε)
    ⟨x,by rwa [Metric.isOpen_ball.interior_eq]⟩ hx hy (range diff) (finite_range _)
  have cl := cv.closure_interior_eq_closure_of_nonempty_interior ne
  choose idx hi using fun z (hz : z ∈ interior t) =>
    (show ∃ i, f z = f x + g i (z-x) by
      obtain ⟨_,⟨i,rfl⟩,eq⟩ := sub (ts (interior_subset hz))
      exact ⟨i,eq⟩)
  let Y (u : V) := fun i : Idx k => f x + g i (u-x)
  have same (a : V) (ha : a ∈ interior t) :
      ∀ᶠ z in 𝓝 a, ∀ i, f z = Y z i → g i = g (idx a ha) := by
    apply eventually_all.mpr
    intro i
    by_cases h : f a = Y a i
    · have eq : g i = g (idx a ha) := by
        apply sub_eq_zero.mp
        apply sep _ (mem_range_self (f := diff) (i,idx a ha)) a ha
        exact sub_eq_zero.mpr (add_left_cancel (h.symm.trans (hi a ha)))
      exact Eventually.of_forall fun _ _ => eq
    have cy : Continuous (fun z => Y z i) :=
      continuous_const.add ((g i).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
    exact ((isOpen_ne_fun cf cy).eventually_mem h).mono fun _ hn he => (hn he).elim
  obtain ⟨u,hu⟩ := ne
  let R (v w : V) := ∀ (hv : v ∈ interior t) (hw : w ∈ interior t), g (idx v hv) = g (idx w hw)
  have a (v) (hv : v ∈ interior t) : R u v := by
    apply cv.interior.isPreconnected.induction₂ R _ _ _ hu hv
    · intro w hw
      filter_upwards [(same w hw).filter_mono nhdsWithin_le_nhds] with z hz
      exact fun _ h => (hz _ (hi z h)).symm
    · exact fun _ _ _ _ hb _ h j ha hc => (h ha hb).trans (j hb hc)
    · exact fun _ _ _ _ h ha hb => (h hb ha).symm
  let p := g (idx u hu)
  refine ⟨idx u hu,interior t,f x - p x,isOpen_interior,cv.interior,
    by rw [cl];exact subset_closure xt,by rw [cl];exact subset_closure yt,?_⟩
  have eq : closure (interior t) ⊆ {z | f z = p z + (f x - p x)} := by
    apply closure_minimal _ (isClosed_eq cf (p.continuous_of_finiteDimensional.add continuous_const))
    intro v hv
    change f v = p v + _
    have eg : g (idx v hv) = p := (a v hv hu hv).symm
    rw [hi v hv,eg,map_sub];ring
  exact fun z hz => eq hz
end Slope
