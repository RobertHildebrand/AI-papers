import Minimal
import Increment
open Set Filter Topology
noncomputable section
namespace Slope
variable {V : Type} [NormedAddCommGroup V] {L : AddSubgroup V} {K : AddSubgroup ℝ}
  {b : V} {f : ℝ → ℝ} {g : V → ℝ} {β A : ℝ}
def merge (A β : ℝ) (f : ℝ → ℝ) (g : V → ℝ) (z : ℝ × V) :=
  (A * g z.2 + β * f (z.1 - A * g z.2)) / (A+β)
def Initial (β : ℝ) (f : ℝ → ℝ) := ∀ t, 0 ≤ t → t ≤ β → f t = t / β

theorem merge_laws (F : Laws K β f) (G : Laws L b g) (pa : 0 < A) (pb : 0 < β)
    (start : Initial β f) :
    Laws (K.prod L) (β+A,b) (merge A β f g) := by
  have pos := add_pos pa pb
  constructor
  · rintro ⟨t,x⟩
    exact div_nonneg (add_nonneg (mul_nonneg pa.le (G.nn _)) (mul_nonneg pb.le (F.nn _))) pos.le
  · simp [merge,G.zero,F.zero]
  · rintro ⟨t,x⟩ ⟨s,y⟩ ⟨hs,hy⟩
    simp only [merge,Prod.fst_add,Prod.snd_add,G.per x y hy]
    rw [show t+s-A*g x = t-A*g x+s by ring,F.per _ s hs]
  · rintro ⟨t,x⟩ ⟨s,y⟩
    let d := A * (g x + g y - g (x+y))
    have nd : 0 ≤ d := mul_nonneg pa.le (sub_nonneg.mpr (G.sub x y))
    have le : β * f d ≤ d := by
      rcases le_total d β with h|h
      · rw [start _ nd h,mul_div_cancel₀ _ pb.ne']
      · exact (mul_le_of_le_one_right pb.le (F.cap d)).trans h
    let u := t-A*g x
    let v := s-A*g y
    have e : t+s-A*g (x+y) = u+v+d := by unfold u v d; ring
    simp only [merge,Prod.fst_add,Prod.snd_add]
    rw [← add_div,div_le_div_iff_of_pos_right pos,e]
    have r := mul_le_mul_of_nonneg_left
      ((F.sub (u+v) d).trans (add_le_add (F.sub u v) le_rfl)) pb.le
    change A*g (x+y)+β*f (u+v+d) ≤ A*g x+β*f u+(A*g y+β*f v)
    have eq : d = A*(g x+g y-g (x+y)) := rfl
    linarith
  · rintro ⟨t,x⟩
    have e : β+A-t-A*g (b-x) = β-(t-A*g x) := by
      linarith [congrArg (fun s => A*s) (G.symm x)]
    simp only [merge,Prod.fst_sub,Prod.snd_sub]
    rw [e,← add_div,div_eq_iff pos.ne']
    linarith [congrArg (fun s => A*s) (G.symm x),
      congrArg (fun s => β*s) (F.symm (t-A*g x))]

variable [NormedSpace ℝ V]
set_option maxHeartbeats 1000000 in
theorem outerFacet (F : MinimalValid K β f) (fac : Facet K β f) (G : MinimalValid L b g)
    (pa : 0 < A) (pb : 0 < β) (start : Initial β f)
    (reg : ContinuousAt g 0 ∨ 2*A ≤ β) :
    Facet (K.prod L) (β+A,b) (merge A β f g) := by
  have lf := laws F
  have lg := laws G
  have lm := merge_laws lf lg pa pb start
  have pos := add_pos pa pb
  refine ⟨lm.valid,?_⟩
  intro w vw tw
  obtain ⟨lw,inc⟩ := preserves lm.minimal vw tw
  let ρ := w (β,0)
  have axis (t : ℝ) : w (t,0) = ρ * f t := by
    apply scaleAxis (u := fun s => w (s,0)) lf fac (fun s => lw.nn _) _ _ _ t
    · intro x z hz
      simpa using lw.per (x,0) (z,0) ⟨hz,L.zero_mem⟩
    · intro x y; simpa using lw.sub (x,0) (y,0)
    · intro x y h
      have e := inc (x,0) (y,0) (by simp [merge,lg.zero,h,mul_add,add_div])
      simpa using e
  let H (x : V) := w (A*g x,x)
  have split (t : ℝ) (x : V) : w (t,x) = H x + ρ*f (t-A*g x) := by
    rw [← axis]
    have e := inc (A*g x,x) (t-A*g x,0) (by
      simp [merge,lg.zero,lf.zero,add_div])
    simpa [H] using e
  let D (x : V) := β*H x - ρ*A*g x
  have nr : 0 ≤ ρ := lw.nn _
  have bound (x : V) : |D x| ≤ β + ρ*A := by
    have h : 0 ≤ H x := lw.nn _
    have k : H x ≤ 1 := lw.cap _
    unfold D
    apply abs_le.mpr
    constructor <;> linarith [mul_nonneg pb.le h,mul_le_of_le_one_right pb.le k,
      mul_nonneg nr pa.le,mul_nonneg (mul_nonneg nr pa.le) (lg.nn x),
      mul_le_of_le_one_right (mul_nonneg nr pa.le) (lg.cap x)]
  have smallD : ∀ᶠ y in 𝓝 (0:V), A*(g y+g (-y)) ≤ β := by
    rcases reg with ct|h
    · have c : ContinuousAt (fun y => A*(g y+g (-y))) 0 := by
        exact continuousAt_const.mul (ct.add ((show ContinuousAt g (-(0:V)) by simpa).comp
          continuousAt_neg))
      exact (c.tendsto.eventually (gt_mem_nhds (by simpa [lg.zero] using pb))).mono
        fun _ h => le_of_lt h
    · exact Eventually.of_forall fun y => by
        linarith [mul_le_of_le_one_right pa.le (lg.cap y),mul_le_of_le_one_right pa.le (lg.cap (-y))]
  have step : ∀ᶠ y in 𝓝 0, ∀ x, D (x+y) = D x + D y := by
    filter_upwards [smallD] with y hy
    intro x
    let d := A*g x+A*g y-A*g (x+y)
    have nd : 0 ≤ d := by unfold d; linarith [mul_le_mul_of_nonneg_left (lg.sub x y) pa.le]
    have l : d ≤ β := by
      have e := lg.sub (x+y) (-y)
      rw [add_neg_cancel_right] at e
      unfold d; linarith [mul_le_mul_of_nonneg_left e pa.le]
    have eq : β * f d = d := by rw [start _ nd l,mul_div_cancel₀ _ pb.ne']
    have e := inc (A*g x,x) (A*g y,y) (by
      simp only [merge,Prod.fst_add,Prod.snd_add,sub_self,lf.zero,mul_zero,add_zero]
      rw [← add_div,eq]; unfold d; ring)
    change w (A*g x+A*g y,x+y) = H x+H y at e
    rw [split] at e
    change H (x+y)+ρ*f d = _ at e
    unfold D
    have z := congrArg (fun r => β*r) e
    have u := congrArg (fun r => ρ*r) eq
    unfold d at z u
    linarith
  have zd := increment D _ bound (by simp [D,H,lg.zero,show w (0,0) = 0 from lw.zero]) step
  have rel (t : ℝ) (x : V) : β*w (t,x) = ρ*(A+β)*merge A β f g (t,x) := by
    have h := zd x
    unfold D at h
    rw [split]
    simp only [merge]
    field_simp
    linarith
  have scale := rel (β+A) b
  rw [lm.one,lw.one,mul_one,mul_one] at scale
  funext z
  obtain ⟨t,x⟩ := z
  exact mul_left_cancel₀ pb.ne' (by rw [rel,← scale])
end Slope
