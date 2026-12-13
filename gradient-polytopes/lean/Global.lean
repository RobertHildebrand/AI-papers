import Pieces
open Filter Topology Set
noncomputable section
namespace Slope
variable {k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {g : Forms V k} {π ψ : V → ℝ}

theorem regular (p : Pieces π g) : Continuous π := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_def.mpr
  intro s hs
  have e : ∀ᶠ y in 𝓝 x, ∀ i, g i y + (π x - g i x) ∈ s := by
    apply eventually_all.mpr
    intro i
    exact ((g i).continuous_of_finiteDimensional.add
      (continuous_const (y := π x - g i x))).continuousAt.preimage_mem_nhds
        (by simpa using hs)
  filter_upwards [p.cover x,e] with y hy ey
  obtain ⟨i,t,c,_,_,hx,hy',a⟩ := hy
  change π y ∈ s
  simpa [a x hx, a y hy'] using ey i

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
theorem regular_sub (sa : Subadd ψ) (z : ψ 0 = 0) (ct : ContinuousAt ψ 0) :
    Continuous ψ := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have a : Tendsto (fun y => ψ (x-y)) (𝓝 x) (𝓝 0) := by
    have t : Tendsto (fun y => x-y) (𝓝 x) (𝓝 0) := by
      simpa [Pi.sub_def] using ((continuous_const (y := x)).sub continuous_id).tendsto x
    simpa [z,Function.comp_def] using ct.tendsto.comp t
  have b : Tendsto (fun y => ψ (y-x)) (𝓝 x) (𝓝 0) := by
    have t : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
      simpa [Pi.sub_def] using (continuous_id.sub (continuous_const (y := x))).tendsto x
    simpa [z,Function.comp_def] using ct.tendsto.comp t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := ψ) (g := fun y => ψ x - ψ (x-y)) (h := fun y => ψ x + ψ (y-x))
  · simpa using (tendsto_const_nhds (x := ψ x)).sub a
  · simpa using (tendsto_const_nhds (x := ψ x)).add b
  · exact Eventually.of_forall fun y => sub_le_iff_le_add.mpr (by simpa using sa y (x-y))
  · exact Eventually.of_forall fun y => by simpa using sa x (y-x)

theorem propagate (p : Pieces π g) (sur : Exposed g)
    (supp : Support π g) (inc : Inherits π ψ) (ct : Continuous ψ)
    (near : ∀ᶠ h in 𝓝 0, ψ h = 0) : ∀ x, ψ x = 0 := by
  have step (i : Idx k) (s : Set V) (c : ℝ) (op : IsOpen s)
      (aff : ∀ z ∈ closure s, π z = g i z + c)
      (x : V) (hx : x ∈ s) : ∀ᶠ y in 𝓝 x, ψ x = ψ y := by
    have shift : Tendsto (fun h => x+h) (𝓝 0) (𝓝 x) := by
      simpa [Pi.add_def] using (continuous_const.add continuous_id : Continuous (fun h : V => x+h)).tendsto 0
    let P := fun h => (∀ j, Wins g j h → π h = g j h) ∧ ψ h = 0 ∧ x+h ∈ s
    obtain ⟨u,hu,eu⟩ := anchor sur i (P := P)
      (Eventually.and supp (near.and (shift.eventually (op.eventually_mem hx))))
    have same (y : V) (hy : y ∈ s) (h : V) (wh : Wins g i h) (ph : P h)
        (he : y+h = x+u) : ψ y = ψ (x+u) := by
      have E := inc y h (by
        rw [aff _ (subset_closure (he.symm ▸ hu.2.2)),aff _ (subset_closure hy),ph.1 i wh,map_add]
        ring)
      rw [he,ph.2.1,add_zero] at E
      exact E.symm
    have t : Tendsto (fun y => x+u-y) (𝓝 x) (𝓝 u) := by
      simpa [Pi.sub_def] using (continuous_const.sub continuous_id : Continuous (fun y : V => x+u-y)).tendsto x
    filter_upwards [op.eventually_mem hx,t.eventually eu] with y hy hey
    exact (same x hx u eu.self_of_nhds.1 hu rfl).trans
      (same y hy _ hey.1 hey.2 (by abel)).symm
  have lc (x : V) (_ : x ∈ (univ : Set V)) : ∀ᶠ y in 𝓝 x, ψ x = ψ y := by
    filter_upwards [p.cover x] with y hy
    obtain ⟨i,s,c,op,cv,hx,hy',a⟩ := hy
    obtain ⟨v,hv⟩ := closure_nonempty_iff.mp (show (closure s).Nonempty from ⟨x,hx⟩)
    have sub : closure s ⊆ {z | ψ z = ψ v} :=
      closure_minimal (fun z hz => locally cv.isPreconnected ψ (step i s c op a) hz hv)
        (isClosed_eq ct continuous_const)
    exact (show ψ x = ψ v from sub hx).trans (show ψ y = ψ v from sub hy').symm
  intro x
  exact (locally isPreconnected_univ ψ lc (mem_univ x) (mem_univ 0)).trans near.self_of_nhds
end Slope
