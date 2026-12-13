import Envelope
open Filter Topology Set
noncomputable section
namespace Slope
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L : AddSubgroup V} {b : V} {k : ℕ} {g : Forms V k}

def Sparse (L : AddSubgroup V) := ∀ R : ℝ, {z : V | z ∈ L ∧ ‖z‖ ≤ R}.Finite
def Inradius (g : Forms V k) (r : ℝ) := ∀ x : V, ∃ i, r*‖x‖ ≤ g i x

theorem distanceExists (sp : Sparse L) {r : ℝ} (pr : 0 < r)
    (rad : Inradius g r) : ∃ d, Envelope L g d := by
  classical
  choose w hw using winner g
  let F := fun x => g (w x) x
  have low (x : V) : r*‖x‖ ≤ F x := by
    obtain ⟨i,hi⟩ := rad x
    exact hi.trans (hw x i)
  have opt (x : V) : ∃ z ∈ L, ∀ y ∈ L, F (x-z) ≤ F (x-y) := by
    let s := {z : V | z ∈ L ∧ F (x-z) ≤ F x}
    have fin : s.Finite := by
      apply (sp (‖x‖+F x/r)).subset
      intro z hz
      refine ⟨hz.1,?_⟩
      have a : ‖x-z‖ ≤ F x/r := (le_div_iff₀ pr).mpr (by linarith [low (x-z),hz.2])
      have c := norm_sub_le x (x-z)
      rw [sub_sub_cancel] at c
      linarith
    have z : (0:V) ∈ s := ⟨L.zero_mem,by simp⟩
    obtain ⟨v,hv,h⟩ := Finset.exists_min_image fin.toFinset (fun y => F (x-y))
      ⟨0,fin.mem_toFinset.mpr z⟩
    have m := fin.mem_toFinset.mp hv
    refine ⟨v,m.1,?_⟩
    intro y hy
    rcases le_total (F (x-y)) (F x) with a|a
    · exact h _ (fin.mem_toFinset.mpr ⟨hy,a⟩)
    exact m.2.trans a
  choose z hz using opt
  exact ⟨fun x => F (x-z x),fun x => ⟨z x,(hz x).1,hw _⟩,
    fun x y hy => ⟨w (x-y),(hz x).2 y hy⟩⟩

variable [FiniteDimensional ℝ V] {d : V → ℝ}
theorem distanceProps (sp : Sparse L) {r : ℝ} (pr : 0 < r)
    (rad : Inradius g r) (env : Envelope L g d) :
    Templates d (range g) ∧ (∀ x, 0 ≤ d x) ∧ d 0 = 0 ∧ Support d g := by
  have low (x z : V) (e : ∀ i, g i (x-z) ≤ d x) : r*‖x-z‖ ≤ d x := by
    obtain ⟨i,hi⟩ := rad (x-z)
    exact hi.trans (e i)
  have nn (x : V) : 0 ≤ d x := by
    obtain ⟨z,_,a⟩ := env.1 x
    exact (mul_nonneg pr.le (norm_nonneg _)).trans (low _ _ a)
  have z : d 0 = 0 := by
    obtain ⟨i,hi⟩ := env.2 0 0 L.zero_mem
    exact le_antisymm (by simpa using hi) (nn 0)
  have ct : Continuous d := by
    apply regular_sub (envSub env) z
    rw [Metric.continuousAt_iff']
    intro ε ep
    have e : ∀ᶠ x in 𝓝 (0:V), ∀ i, g i x < ε :=
      eventually_all.mpr fun i => (g i).continuous_of_finiteDimensional.continuousAt.eventually
        (gt_mem_nhds (by simpa using ep))
    filter_upwards [e] with x hx
    obtain ⟨i,hi⟩ := env.2 x 0 L.zero_mem
    simpa [Real.dist_eq,z,abs_of_nonneg (nn x)] using
      lt_of_le_of_lt (by simpa using hi : d x ≤ g i x) (hx i)
  have localMin (x : V) : ∀ᶠ y in 𝓝 x, ∃ w ∈ L,
      (∀ i, g i (y-w) ≤ d y) ∧ (∀ i, g i (y-w) = d y → g i (x-w) = d x) := by
    let R := ‖x‖+1+(d x+1)/r
    have test : ∀ᶠ y in 𝓝 x, ∀ w ∈ {v : V | v ∈ L ∧ ‖v‖ ≤ R},
        ∀ i, g i (y-w) = d y → g i (x-w) = d x := by
      apply (eventually_all_finite (sp R)).mpr
      intro w _
      apply eventually_all.mpr
      intro i
      by_cases h : g i (x-w) = d x
      · exact Eventually.of_forall fun _ _ => h
      have c : Continuous (fun y => g i (y-w)) :=
        (g i).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
      exact ((isOpen_ne_fun c ct).eventually_mem h).mono fun _ a e => (a e).elim
    filter_upwards [test,ct.continuousAt.eventually (gt_mem_nhds (lt_add_one (d x))),
      continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖x‖))] with y h a c
    obtain ⟨w,hw,e⟩ := env.1 y
    refine ⟨w,hw,e,h w ⟨hw,?_⟩⟩
    have u : ‖y-w‖ ≤ (d x+1)/r := (le_div_iff₀ pr).mpr (by linarith [low y w e])
    have t := norm_sub_le y (y-w)
    rw [sub_sub_cancel] at t
    unfold R; linarith
  refine ⟨?_,nn,z,?_⟩
  · intro x
    filter_upwards [localMin x] with y h
    obtain ⟨w,hw,e,t⟩ := h
    obtain ⟨i,hi⟩ := env.2 y w hw
    have a := t i (le_antisymm (e i) hi)
    refine ⟨g i,mem_range_self _,?_⟩
    rw [← a,le_antisymm hi (e i),map_sub,map_sub,map_sub]; ring
  · have valid : ∀ᶠ y in 𝓝 (0:V), ∀ w ∈ {v : V | v ∈ L ∧ ‖v‖ ≤ 2},
        w ≠ 0 → ‖y-w‖ > d y/r := by
      apply (eventually_all_finite (sp 2)).mpr
      intro w _
      by_cases e : w = 0
      · exact Eventually.of_forall fun _ ne => (ne e).elim
      have cn : Continuous (fun y => ‖y-w‖) := (continuous_id.sub continuous_const).norm
      have lt : d 0/r < ‖(0:V)-w‖ := by simpa [z] using norm_pos_iff.mpr e
      exact ((isOpen_lt (ct.div_const r) cn).eventually_mem lt).mono fun _ h _ => h
    unfold Support
    filter_upwards [valid,ct.continuousAt.eventually (gt_mem_nhds (by simpa [z] using pr : d 0 < r)),
      continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp : ‖(0:V)‖ < 1))] with y v a c
    obtain ⟨w,hw,e⟩ := env.1 y
    have l : ‖y-w‖ ≤ d y/r := (le_div_iff₀ pr).mpr (by linarith [low y w e])
    have u := norm_sub_le y (y-w)
    rw [sub_sub_cancel] at u
    have w0 : w = 0 := by
      by_contra ne
      exact (not_lt_of_ge l) (v w ⟨hw,by linarith [(div_lt_one pr).mpr a]⟩ ne)
    subst w
    obtain ⟨j,hj⟩ := env.2 y 0 hw
    simp only [sub_zero] at hj e
    exact fun i wi => le_antisymm (hj.trans (wi j)) (e i)
end Slope
