import EShear
import EChart
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 2400000
variable {I : Type} [Fintype I] [DecidableEq I]

theorem many_lower (b l : I → ℕ) (N F : ℕ) (hn : 8 ≤ N) (hf : 0 < F)
    (k : I → ℤ) (W : I → ℝ) (K D C : ℝ)
    (hc : C = 8*((Fintype.card I:ℝ)+1)) (hd : 16*C ≤ D)
    (df : (F:ℝ) < D) (dk : 4*Fintype.card I*K ≤ D)
    (hb : ∀ i, 0 < b i) (hk : ∀ i, |(k i:ℝ)| * b i ≤ K*N)
    (hw : ∀ i, 0 < W i ∧ W i ≤ N)
    (hl : ∀ i, b i ≤ effective b l i) (le : ∀ i, effective b l i ≤ N)
    (sq : ∀ i, W i*b i ≤ 4*(effective b l i:ℝ)^2)
    (U : Set (Option I → ℝ))
    (cone : ∀ t : Option I → ℝ, t none = 1 →
      (∀ i, |(F:ℝ)*t (some i)-k i| ≤ (N:ℝ)/W i) → t ∈ closure (rays U))
    (s : Finset I) (ht : 0 < scale (effective b l) N s)
    (mx : ∀ t, scale (effective b l) N t ≤ scale (effective b l) N s) :
    price b l N s ≤ 4*D^Fintype.card I*C*3^Fintype.card I * cap U (rect (sides b (2*N))) := by
  let Q := effective b l
  have hp : 0 < N := by omega
  have hq (i) : 0 < Q i := (hb i).trans_le (hl i)
  have all (t : Finset I) : (N:ℝ) * (∏ i ∈ t, (Q i:ℝ)) ≤ scale Q N s ^ (t.card+2) := by
    have pos : 0 < ∏ i ∈ t, (Q i:ℝ) := prod_pos fun i _ => by exact_mod_cast hq i
    have hpos : 0 < scale Q N t := Real.rpow_pos_of_pos (mul_pos (by positivity) pos) _
    rw [← scale_pow]
    exact pow_le_pow_left₀ hpos.le (mx t) _
  have cp : 1 ≤ C := by rw [hc];linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]
  have c0 : 0 < C := by linarith
  have d0 : 0 < D := by linarith
  obtain ⟨n,z,G,a,w,_,hz,ha,hw',hs,hsize,hsep⟩ :=
    rounded (fun i => (Q i:ℝ)) b hn (fun i => by dsimp only;exact_mod_cast hq i) hb
      (fun i => by dsimp only;exact_mod_cast hl i) (fun i => by dsimp only;exact_mod_cast le i)
      _ ht all ⟨s,(scale_pow Q N s).symm⟩ C hc D (by linarith)
  let u := fun (x : Pts n) i => (x i).val
  let f := fun x => skew F k (u x) (z x)
  let t := fun x => direction F k a w (fun i => (u x i:ℝ))
  have sep (x) (hx : x ∈ G) (y) (ne : x ≠ y) : form (t x) (f y) < form (t x) (f x) := by
    unfold t f
    rw [skew_score F hf,skew_score F hf]
    exact hsep x hx y ne
  have inj : Set.InjOn f (G : Set _) := by
    intro x hx y _ eq
    by_contra ne
    exact (sep x hx y ne).ne (congrArg (form (t x)) eq.symm)
  apply hsize.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Nat.cast_le.mpr
  rw [← card_image_of_injOn inj]
  apply cap_le
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact skew_mem F N k b (u x) (z x) K D d0 df dk hb hk (hs x) (hz x)
  apply (closure_wins _ _).mpr
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  refine ⟨t x,cone _ rfl ?_,?_⟩
  · intro i
    have qi : 0 < (Q i:ℝ) := by exact_mod_cast hq i
    have bi : 0 < (b i:ℝ) := by exact_mod_cast hb i
    have ff : (F:ℝ) ≠ 0 := by positivity
    have e : (F:ℝ)*t x (some i)-k i = 2*w i*(u x i:ℝ)-a i := by
      simp only [t,direction]
      field_simp
      ring
    rw [e,hw']
    have one : 1 ≤ (N:ℝ)/W i := (one_le_div (hw i).1).mpr (hw i).2
    have cv := small_curve N (W i) (b i) (Q i) C (u x i) (by positivity) (hw i).1 bi qi cp (sq i)
      ((hs x i).trans (div_le_div_of_nonneg_left bi.le (by positivity) hd))
    apply abs_le.mpr
    exact ⟨by linarith [(ha i).2,show 0 ≤ 2*((N:ℝ)/C/(Q i:ℝ)^2)*(u x i:ℝ) by positivity],
      by linarith [(ha i).1]⟩
  intro v hv ne
  obtain ⟨y,_,rfl⟩ := mem_image.mp hv
  exact sep x hx y (fun h => ne (congrArg f h))
end Sector
