import Global
import Group
open Filter Topology Set
noncomputable section
namespace Slope
variable {k : ℕ} {V : Type} [NormedAddCommGroup V]
  {L : AddSubgroup V} {b : V} {π ψ : V → ℝ}

theorem competitor (m : MinimalValid L b π) (v : Valid L b ψ)
    (tight : ∀ l, Tight L b π l → Tight L b ψ l) :
    (∀ x, ψ x ∈ Icc 0 1) ∧ ψ b = 1 ∧ Subadd ψ ∧ Inherits π ψ := by
  obtain ⟨z,_,symm⟩ := basics m
  have pair (x : V) : ψ x + ψ (b-x) = 1 := by
    simpa using (tight [x,b-x] ⟨by simp,by simp [symm x]⟩).2
  refine ⟨fun x => ⟨v.1 x,by linarith [pair x,v.1 (b-x)]⟩,?_,?_,?_⟩
  · simpa using (tight [b] ⟨by simp,by simpa [z] using symm b⟩).2
  · intro x y
    have e := v.2 [x,y,b-(x+y)] (by simp; abel_nf; simp)
    simp only [consCost,nilCost] at e
    linarith [pair (x+y)]
  · intro x y h
    have t : Tight L b π [x,y,b-(x+y)] := by
      constructor
      · simp; abel_nf; simp
      · simp only [consCost,nilCost]; linarith [symm (x+y)]
    have e := (tight _ t).2
    simp only [consCost,nilCost] at e
    linarith [pair (x+y)]

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V] {g : Forms V k}

theorem rigid_facet (p : Pieces π g) (sur : Exposed g) (rig : Rigid g)
    (m : MinimalValid L b π) : Facet L b π := by
  obtain ⟨z,sa,sy⟩ := basics m
  have bd : ∀ x, π x ∈ Icc 0 1 := fun x =>
    ⟨m.1.1 x,by linarith [sy x,m.1.1 (b-x)]⟩
  refine ⟨m.1,?_⟩
  intro u vu tight
  obtain ⟨bu,ub,su,inc⟩ := competitor m vu tight
  obtain ⟨c,a,h⟩ := germ p z sa sur rig su bu inc
  have cp := regular p
  have ca := a.continuous_of_finiteDimensional
  have cu : Continuous u := regular_sub su (by simpa [z] using h.self_of_nhds)
    (((continuous_const.mul cp).add ca : Continuous (fun x => c * π x + a x)).continuousAt.congr (EventuallyEq.symm (show u =ᶠ[𝓝 0] (fun x => c * π x + a x) from h)))
  let f := fun x => u x - c * π x - a x
  have e : ∀ x, f x = 0 := by
    apply propagate p sur (support p z sa).1
    · intro x y he
      unfold f
      rw [inc x y he,he,map_add]
      ring
    · exact (cu.sub (continuous_const.mul cp)).sub ca
    · filter_upwards [h] with x hx
      unfold f
      rw [hx]; ring
  have zero (x : V) : a x = 0 := by
    by_contra ne
    let y := ((2 + |c|) / a x) • x
    have ay : a y = 2 + |c| := by
      rw [show y = _ from rfl,map_smul,smul_eq_mul,div_mul_cancel₀ _ ne]
    have low : -( |c| ) ≤ c * π y := by
      have eq : |c * π y| ≤ |c| := by
        rw [abs_mul,abs_of_nonneg (bd y).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (bd y).2
      exact (abs_le.mp eq).1
    have ey := e y
    unfold f at ey
    linarith [(bu y).2]
  have pb : π b = 1 := by simpa [z] using sy b
  have one : c = 1 := by
    have eb := e b
    unfold f at eb
    rw [ub,pb,zero] at eb
    linarith
  funext x
  have ex := e x
  unfold f at ex
  rw [one,zero] at ex
  linarith

theorem slope_facet (dim : Module.finrank ℝ V = k) (p : Pieces π g)
    (gen : Genuine π) (m : MinimalValid L b π) : Facet L b π := by
  have bd : ∀ x, π x ∈ Icc 0 1 := fun x =>
    ⟨m.1.1 x,by linarith [(basics m).2.2 x,m.1.1 (b-x)]⟩
  have sur := diff_surj p gen bd dim
  apply rigid_facet p (peak g sur) _ m
  intro q w
  exact rigid g q sur fun x i j hi hj =>
    le_antisymm (w x j hj i) (w x i hi j)

theorem distinct (dim : Module.finrank ℝ V = k) (p : Pieces π g)
    (gen : Genuine π) (m : MinimalValid L b π) : Function.Injective g := by
  have bd : ∀ x, π x ∈ Icc 0 1 := fun x =>
    ⟨m.1.1 x,by linarith [(basics m).2.2 x,m.1.1 (b-x)]⟩
  intro i j eq
  obtain ⟨x,hx⟩ := peak g (diff_surj p gen bd dim) j
  by_contra ne
  exact (hx i ne).ne (by rw [eq])
end Slope
