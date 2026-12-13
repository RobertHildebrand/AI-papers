import Cone
open Filter Topology Set
noncomputable section
namespace Slope
variable {k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {g : Forms V k} {π ψ : V → ℝ}

-- Local closed-cell formulation. Slots may repeat.
structure Pieces (π : V → ℝ) (g : Forms V k) : Prop where
  realized : ∀ i, ∃ x, ∀ᶠ h in 𝓝 0, π (x+h) = π x + g i h
  cover : ∀ x, ∀ᶠ y in 𝓝 x, ∃ (i : Idx k) (s : Set V) (c : ℝ),
    IsOpen s ∧ Convex ℝ s ∧ x ∈ closure s ∧ y ∈ closure s ∧
    ∀ z ∈ closure s, π z = g i z + c

def Genuine (π : V → ℝ) := ∀ v, (∀ x (t : ℝ), π (x + t • v) = π x) → v = 0
def Subadd (π : V → ℝ) := ∀ x y, π (x+y) ≤ π x + π y

theorem locally {X : Type} [TopologicalSpace X] {s : Set X} (hc : IsPreconnected s)
    (f : X → ℝ) (h : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, f x = f y) {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) : f x = f y :=
  hc.induction₂ (fun a b => f a = f b) (fun a ha => (h a ha).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ e d => e.trans d) (fun _ _ _ _ e => e.symm) hx hy

theorem diff_surj (p : Pieces π g) (gen : Genuine π) (bd : ∀ x, π x ∈ Icc 0 1)
    (dim : Module.finrank ℝ V = k) : Function.Surjective (D g) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [dim,Module.finrank_pi,Fintype.card_fin])).mp
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have eq (i : Idx k) : g i v = g none v := by
    cases i with
    | none => rfl
    | some j => exact sub_eq_zero.mp (congrFun hv j)
  have line (x : V) (t : ℝ) : π (x + t • v) = π x + t * g none v := by
    let f := fun r : ℝ => π (x+r • v) - r * g none v
    have h : ∀ r ∈ (univ : Set ℝ), ∀ᶠ u in 𝓝 r, f r = f u := by
      intro r _
      have ct : Continuous (fun u : ℝ => x + u • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      filter_upwards [ct.continuousAt.tendsto.eventually (p.cover (x+r • v))] with u hu
      obtain ⟨i,s,c,_,_,hr,hu',a⟩ := hu
      unfold f
      rw [a _ hr,a _ hu',map_add,map_add,map_smul,map_smul,eq]
      simp [smul_eq_mul]; ring
    have e := locally isPreconnected_univ f h (mem_univ t) (mem_univ 0)
    simp [f] at e
    linarith
  have z : g none v = 0 := by
    by_contra ne
    have b := (bd (0 + (2 / g none v) • v)).2
    rw [line,div_mul_cancel₀ _ ne] at b
    linarith [(bd 0).1]
  exact gen v fun x t => by simp [line x t,z]

omit [FiniteDimensional ℝ V] in
theorem support (p : Pieces π g) (zero : π 0 = 0) (sa : Subadd π) :
    Support π g ∧ ∀ᶠ x in 𝓝 0, ∃ i, Wins g i x ∧ π x = g i x := by
  have low : ∀ᶠ h in 𝓝 0, ∀ i, g i h ≤ π h := by
    apply eventually_all.mpr
    intro i
    obtain ⟨x,hx⟩ := p.realized i
    filter_upwards [hx] with h he using by linarith [sa x h]
  have att : ∀ᶠ h in 𝓝 0, ∃ i, π h = g i h := by
    filter_upwards [p.cover 0] with h hh
    obtain ⟨i,s,c,_,_,hz,h',a⟩ := hh
    have e := a _ hz
    simp [zero] at e
    exact ⟨i,by simpa [← e] using a _ h'⟩
  constructor
  · filter_upwards [low,att] with x h e
    obtain ⟨j,hj⟩ := e
    intro i w
    exact le_antisymm (hj.le.trans (w j)) (h i)
  · filter_upwards [low,att] with x h e
    obtain ⟨j,hj⟩ := e
    exact ⟨j,fun i => (h i).trans hj.le,hj⟩

theorem germ (p : Pieces π g) (zero : π 0 = 0) (sa : Subadd π)
    (sur : Exposed g) (rig : Rigid g) (su : Subadd ψ) (bd : ∀ x, ψ x ∈ Icc 0 1) (inc : Inherits π ψ) :
    ∃ (c : ℝ) (a : V →ₗ[ℝ] ℝ), ∀ᶠ x in 𝓝 0, ψ x = c * π x + a x := by
  obtain ⟨supp,att⟩ := support p zero sa
  choose q hq using cone sur supp bd inc
  have win (x : V) (i : Idx k) (wi : Wins g i x) : Wins q i x := by
    intro j
    obtain ⟨p,hp,near⟩ := anchor sur j (hq j)
    have shift : Tendsto (fun n => p + divN n x) atTop (𝓝 p) := by
      simpa using (tendsto_const_nhds (x := p)).add (small x)
    obtain ⟨n,hn,hi,hj⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (((small x).eventually (hq i)).and (shift.eventually near))).exists
    have w : Wins g i (divN n x) := by
      intro m
      simp only [divN,map_smul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (wi m) (by positivity)
    have e := su p (divN n x)
    rw [hj.2 hj.1,hp near.self_of_nhds.1,hi w,map_add] at e
    simp only [add_le_add_iff_left,divN,map_smul,smul_eq_mul] at e
    exact le_of_mul_le_mul_left e (by positivity : (0:ℝ) < (n:ℝ)⁻¹)
  obtain ⟨c,a,h⟩ := rig q win
  refine ⟨c,a,?_⟩
  filter_upwards [att,eventually_all.mpr hq] with x hx ex
  obtain ⟨i,w,e⟩ := hx
  rw [ex i w,h,e]
end Slope
