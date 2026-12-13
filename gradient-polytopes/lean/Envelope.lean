import Template
import Extension
open Filter Topology Set
noncomputable section
namespace Slope
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {d f h : V → ℝ} {L : AddSubgroup V} {b : V} {B : Set (V →ₗ[ℝ] ℝ)}
  {k : ℕ} {g : Forms V k}

theorem Templates.reflArg (t : Templates d B) (b : V) :
    Templates (fun x => 1-d (b-x)) B := by
  intro x
  filter_upwards [((continuous_const.sub continuous_id : Continuous (fun y : V => b-y)).tendsto x).eventually
    (t (b-x))] with y hy
  obtain ⟨p,hp,e⟩ := hy
  refine ⟨p,hp,?_⟩
  simp only [Pi.sub_apply] at e
  rw [e,map_sub,map_sub,map_sub,map_sub]; ring

variable [FiniteDimensional ℝ V]
theorem Templates.minF (t : Templates d B) (s : Templates f B) (fin : B.Finite) :
    Templates (fun x => min (d x) (f x)) B := by
  intro x
  rcases lt_trichotomy (d x) (f x) with e|e|e
  · filter_upwards [t x,(isOpen_lt (t.cont fin) (s.cont fin)).eventually_mem e] with y hy lt
    simpa only [min_eq_left e.le,min_eq_left (show d y < f y from lt).le] using hy
  · filter_upwards [t x,s x] with y hy sy
    rcases le_total (d y) (f y) with a|a
    · simpa only [min_eq_left a,min_eq_left e.le] using hy
    · simpa only [min_eq_right a,min_eq_right e.ge] using sy
  · filter_upwards [s x,(isOpen_lt (s.cont fin) (t.cont fin)).eventually_mem e] with y hy lt
    simpa only [min_eq_right e.le,min_eq_right (show f y < d y from lt).le] using hy

theorem Templates.clipF (t : Templates d B) (s : Templates h B) (fin : B.Finite) :
    Templates (clip b d h) B := by
  have a := ((s.reflArg b).minF t fin).reflArg b
  have e : (fun x => 1-min (1-h (b-(b-x))) (d (b-x))) =
      (fun x => max (h x) (1-d (b-x))) := by
    funext x
    simp only [sub_sub_cancel,min_def,max_def]
    split_ifs <;> linarith
  exact t.minF (e ▸ (show Templates (fun x => 1-min (1-h (b-(b-x))) (d (b-x))) B from a)) fin

-- The minimizing translate is all that is needed for the global estimate.
def Envelope (L : AddSubgroup V) (g : Forms V k) (d : V → ℝ) :=
  (∀ x, ∃ z ∈ L, ∀ i, g i (x-z) ≤ d x) ∧
  (∀ x, ∀ z ∈ L, ∃ i, d x ≤ g i (x-z))

theorem controlled (t : Templates h (range g)) (per : Periods L h)
    (env : Envelope L g d) : Controlled d h := by
  intro x y
  obtain ⟨z,hz,e⟩ := env.1 x
  have a := t.along (finite_range _) (x-z) y (d x) (by rintro _ ⟨i,rfl⟩; exact e i)
  rw [show x+y=(y+(x-z))+z by abel,per _ _ hz]
  linarith

omit [FiniteDimensional ℝ V] in
theorem envSub (env : Envelope L g d) : Subadd d := by
  intro x y
  obtain ⟨z,hz,e⟩ := env.1 x
  obtain ⟨w,hw,r⟩ := env.1 y
  obtain ⟨i,hi⟩ := env.2 (x+y) (z+w) (L.add_mem hz hw)
  rw [add_sub_add_comm,map_add] at hi
  exact hi.trans (add_le_add (e _) (r _))

omit [FiniteDimensional ℝ V] in
theorem envPer (env : Envelope L g d) : Periods L d := by
  have le (x z : V) (hz : z ∈ L) : d (x+z) ≤ d x := by
    obtain ⟨w,hw,e⟩ := env.1 x
    obtain ⟨i,hi⟩ := env.2 (x+z) (w+z) (L.add_mem hw hz)
    rw [add_sub_add_right_eq_sub] at hi
    exact hi.trans (e i)
  exact fun x z hz => le_antisymm (le x z hz) (by simpa using le (x+z) (-z) (L.neg_mem hz))

theorem realizeClip (env : Envelope L g d) (dPL : Templates d (range g))
    (nd : ∀ x, 0 ≤ d x) (zero : d 0=0) (hit : 1 ≤ d b)
    (near : Support d g) (ex : Exposed g)
    (ph : Periods L h) (th : Templates h (range g)) (sh : ∀ x, h x + h (b-x)=1)
    (low : ∀ x, 1/3 ≤ h x) :
    MinimalValid L b (clip b d h) ∧ grads (clip b d h) = range g ∧
    Templates (clip b d h) (range g) := by
  have fin := finite_range g
  have tpl := dPL.clipF (b := b) th fin
  refine ⟨medianMinimal nd zero (envPer env) (envSub env) hit ph sh low
    (controlled th ph env),Subset.antisymm (tpl.gradSub fin) ?_,tpl⟩
  rintro _ ⟨i,rfl⟩
  have sm : ∀ᶠ y in 𝓝 0, d y < 1/3 :=
    (dPL.cont fin).continuousAt.eventually (gt_mem_nhds (by rw [zero]; norm_num))
  obtain ⟨x,_,ne⟩ := anchor ex i (Eventually.and near sm)
  refine ⟨x,?_⟩
  have shift : Tendsto (fun v => x+v) (𝓝 0) (𝓝 x) := by
    simpa [Pi.add_def] using (continuous_const.add continuous_id : Continuous (fun a : V => x+a)).tendsto 0
  filter_upwards [shift.eventually ne] with v hv
  have hx := ne.self_of_nhds
  rw [medianNear _ hv.2.2 (low _),medianNear _ hx.2.2 (low _),hv.2.1 _ hv.1,
      hx.2.1 _ hx.1,map_add]
end Slope
