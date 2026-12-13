import Formula
import Median
open Filter Topology Set
noncomputable section
namespace Slope
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : V → ℝ} {B : Set (V →ₗ[ℝ] ℝ)}
def Templates (f : V → ℝ) (B : Set (V →ₗ[ℝ] ℝ)) :=
  ∀ x, ∀ᶠ y in 𝓝 x, ∃ p ∈ B, f y = f x + p (y-x)

omit [FiniteDimensional ℝ V] in
theorem pieceTemplates {k : ℕ} {g : Forms V k} (p : Pieces f g) :
    Templates f (range g) := by
  intro x
  filter_upwards [p.cover x] with y hy
  obtain ⟨i,s,c,_,_,hx,hy,a⟩ := hy
  exact ⟨g i,mem_range_self i,by rw [a _ hx,a _ hy,map_sub]; ring⟩

theorem Templates.cont (h : Templates f B) (fin : B.Finite) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_def.mpr
  intro s hs
  have near : ∀ᶠ y in 𝓝 x, ∀ p ∈ B, f x + p (y-x) ∈ s := by
    apply (eventually_all_finite fin).mpr
    intro p _
    have ct : Continuous (fun y => f x + p (y-x)) :=
      continuous_const.add (p.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
    exact ct.continuousAt.preimage_mem_nhds (by simpa using hs)
  filter_upwards [h x,near] with y hy ny
  obtain ⟨p,hp,e⟩ := hy
  change f y ∈ s
  rw [e]; exact ny p hp

theorem Templates.along (h : Templates f B) (fin : B.Finite) (v x : V) (r : ℝ)
    (upper : ∀ p ∈ B, p v ≤ r) : f (x+v) ≤ f x + r := by
  by_contra! bad
  obtain ⟨a,ha,hb⟩ := exists_between (by linarith : r < f (x+v)-f x)
  let F (t : ℝ) := f (x+t • v) - a*t
  have ct : Continuous (fun t : ℝ => x+t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have cf : Continuous F := ((h.cont fin).comp ct).sub (continuous_const.mul continuous_id)
  obtain ⟨t,ht,mx⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) cf.continuousOn
  have pos : 0 < t := by
    rcases ht.1.eq_or_lt with e|e
    · subst t
      have k : F 1 ≤ F 0 := mx (right_mem_Icc.mpr zero_le_one)
      simp [F] at k
      linarith
    exact e
  obtain ⟨u,ut,up,p,hp,e⟩ := ((lt_mem_nhds pos : Ioi 0 ∈ 𝓝 t) |> fun h0 =>
    (show ∀ᶠ u in 𝓝 t, 0 < u from h0).and ((ct.tendsto t).eventually (h _))).exists_lt
  have m : F u ≤ F t := mx ⟨up.le,ut.le.trans ht.2⟩
  have d : x+u • v-(x+t • v) = (u-t) • v := by rw [sub_smul]; abel
  simp only [d,map_smul,smul_eq_mul] at e
  unfold F at m
  linarith [mul_pos (sub_pos.mpr ut) (sub_pos.mpr ((upper p hp).trans_lt ha))]

theorem Templates.refineOpen (h : Templates f B) (fin : B.Finite) :
    ∀ x, ∀ s ∈ 𝓝 x, ∃ y ∈ s, ∃ p ∈ B, AffAt f p y := by
  intro x s hs
  obtain ⟨t,ht,op,hx⟩ := eventually_nhds_iff.mp
    ((show ∀ᶠ y in 𝓝 x, y ∈ s from hs).and (h x))
  have cover : ∀ y ∈ t, ∃ p ∈ B, f y = f x + p (y-x) := fun y hy => (ht y hy).2
  have ct := h.cont fin
  clear h
  suffices aux : ∀ U : Set V, IsOpen U → U.Nonempty → U ⊆ s →
      (∀ y ∈ U, ∃ p ∈ B, f y = f x + p (y-x)) →
      ∃ y ∈ s, ∃ p ∈ B, AffAt f p y from aux t op ⟨x,hx⟩ (fun y hy => (ht y hy).1) cover
  clear cover ht
  induction B,fin using Set.Finite.induction_on with
  | empty =>
    rintro U _ ⟨y,hy⟩ _ k
    obtain ⟨p,hp,_⟩ := k y hy
    contradiction
  | @insert p B _ _ ih =>
    intro U o ne sub k
    let E := {y | f y = f x + p (y-x)}
    have cl : IsClosed E := isClosed_eq ct
      (continuous_const.add (p.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)))
    by_cases e : U ⊆ E
    · obtain ⟨y,hy⟩ := ne
      refine ⟨y,sub hy,p,mem_insert _ _,?_⟩
      have shift : Tendsto (fun v => y+v) (𝓝 0) (𝓝 y) := by
        simpa [Pi.add_def] using (continuous_const.add continuous_id : Continuous (fun a : V => y+a)).tendsto 0
      unfold AffAt
      filter_upwards [shift.eventually (o.eventually_mem hy)] with v hv
      have u : f (y+v) = _ := show f (y+v) = f x + p (y+v-x) from e hv
      have w : f y = f x + p (y-x) := e hy
      rw [u,w,map_sub,map_add,map_sub]; ring
    obtain ⟨y,hy,ey⟩ := not_subset.mp e
    suffices h : ∀ z ∈ U ∩ Eᶜ, ∃ l ∈ B, f z = f x + l (z-x) by
      obtain ⟨z,hz,l,hl,aff⟩ := ih (U ∩ Eᶜ) (o.inter cl.isOpen_compl) ⟨y,hy,ey⟩ (fun _ a => sub a.1) h
      exact ⟨z,hz,l,Or.inr hl,aff⟩
    intro z hz
    obtain ⟨l,hl,v⟩ := k z hz.1
    rcases hl with rfl|hl
    · exact (hz.2 v).elim
    exact ⟨l,hl,v⟩
theorem Templates.rich (h : Templates f B) (fin : B.Finite) : Rich f := by
  intro x s hs
  obtain ⟨y,hy,p,_,a⟩ := h.refineOpen fin x s hs
  exact ⟨y,hy,p,a⟩

theorem Templates.gradSub (h : Templates f B) (fin : B.Finite) : grads f ⊆ B := by
  rintro p ⟨x,hx⟩
  obtain ⟨y,hy,q,hq,eq⟩ := h.refineOpen fin x {y | AffAt f p y} (atOpen hx)
  rw [uniqueAt hy eq]
  exact hq
end Slope
