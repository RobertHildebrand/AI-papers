import Count
open Set Filter Topology
open scoped Classical
namespace Slope
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A β : ℝ} {f : ℝ → ℝ} {g : V → ℝ}
def AffAt (g : V → ℝ) (p : V →ₗ[ℝ] ℝ) (x : V) :=
  ∀ᶠ h in 𝓝 0, g (x+h) = g x + p h
def Rich (g : V → ℝ) :=
  ∀ (x : V) (s : Set V), s ∈ 𝓝 x → ∃ y ∈ s, ∃ p, AffAt g p y

theorem atOpen {x : V} {p : V →ₗ[ℝ] ℝ} (h : AffAt g p x) :
    ∀ᶠ y in 𝓝 x, AffAt g p y := by
  have e : ∀ᶠ y in 𝓝 x, g y = g x + p (y-x) := by
    have t : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
      simpa [Pi.sub_def] using (continuous_id.sub (continuous_const (y := x))).tendsto x
    filter_upwards [t.eventually h] with y hy
    simpa using hy
  filter_upwards [eventually_eventually_nhds.mpr e] with y hy
  have shift : Tendsto (fun v => y+v) (𝓝 0) (𝓝 y) := by
    simpa [Pi.add_def] using (continuous_const.add continuous_id : Continuous (fun a : V => y+a)).tendsto 0
  unfold AffAt
  filter_upwards [shift.eventually hy] with v hv
  rw [hv,hy.self_of_nhds,map_sub,map_add,map_sub]; ring

theorem uniqueAt {x : V} {p q : V →ₗ[ℝ] ℝ} (a : AffAt g p x) (b : AffAt g q x) : p = q := by
  ext v
  obtain ⟨n,hn,e,r⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((small v).eventually (Eventually.and a b))).exists
  have z := add_left_cancel (e.symm.trans r)
  simp only [divN,map_smul,smul_eq_mul] at z
  exact mul_left_cancel₀ (by positivity : (n:ℝ)⁻¹ ≠ 0) z

variable [FiniteDimensional ℝ V]
theorem atLayer {p : V →ₗ[ℝ] ℝ} {x : V} {s t : ℝ}
    (hg : AffAt g p x) (hf : ∀ᶠ h in 𝓝 (0:ℝ),
      f (t-A*g x+h) = f (t-A*g x) + s*h) :
    AffAt (merge A β f g) (layer A β (s,p)) (t,x) := by
  have ct : Continuous (fun z : ℝ × V => z.1 - A*p z.2) :=
    continuous_fst.sub (continuous_const.mul (p.continuous_of_finiteDimensional.comp continuous_snd))
  have tt : Tendsto (fun z : ℝ × V => z.1 - A*p z.2) (𝓝 0) (𝓝 0) := by
    simpa using ct.tendsto 0
  unfold AffAt
  filter_upwards [continuousAt_snd.tendsto.eventually hg,tt.eventually hf] with z hz h
  obtain ⟨u,v⟩ := z
  simp only [merge,Prod.fst_add,Prod.snd_add,layerVal,hz]
  rw [show t+u-A*(g x+p v)=t-A*g x+(u-A*p v) by ring,h]
  ring

theorem mergeGrads (pa : 0 < A) (pb : 0 < β) (rich : Rich g) :
    grads (merge A β f g) = layer A β '' (slopes f ×ˢ grads g) := by
  ext l
  constructor
  · rintro ⟨⟨t,x⟩,h⟩
    have shift : Tendsto (fun y => (t,y)) (𝓝 x) (𝓝 (t,x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    obtain ⟨y,hy,p,hp⟩ := rich x {y | AffAt (merge A β f g) l (t,y)}
      (shift.eventually (atOpen h))
    change AffAt (merge A β f g) l (t,y) at hy
    let s := (A+β)*l (1,0)/β
    have slope : ∀ᶠ u in 𝓝 (0:ℝ), f (t-A*g y+u) = f (t-A*g y) + s*u := by
      have t0 : Tendsto (fun u : ℝ => (u,(0:V))) (𝓝 0) (𝓝 0) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      filter_upwards [t0.eventually hy] with u hu
      have e : l (u,0) = u * l (1,0) := by
        simpa using (l.map_smul u ((1:ℝ),(0:V)))
      simp only [merge,Prod.fst_add,Prod.snd_add,add_zero,e] at hu
      rw [show t+u-A*g y=t-A*g y+u by ring] at hu
      have z := add_pos pa pb
      unfold s
      field_simp at hu ⊢
      linarith
    exact ⟨(s,p),⟨⟨_,slope⟩,⟨y,hp⟩⟩,uniqueAt (atLayer hp slope) hy⟩
  · rintro ⟨⟨s,p⟩,⟨⟨u,hu⟩,⟨x,hx⟩⟩,rfl⟩
    exact ⟨(u+A*g x,x),atLayer hx (by rw [add_sub_cancel_right]; exact hu)⟩
end Slope
