import BCensus
import Mathlib.Tactic.Module
open Finset
open scoped Classical
noncomputable section
namespace Body
open Grid
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]

def mesh (J : Type) [Fintype J] := Fintype.card J * (Fintype.card J+1)
def cloud (A : Finset (J → ℤ)) := hull (A.image vec)
def dirs (A : Finset (J → ℤ)) (k : ℕ) : Set (J → ℤ) :=
  {v | ∃ u ∈ cloud A, ∃ w ∈ cloud A,
    (mesh J:ℝ) • ((2:ℝ)^(k+1) • vec v) = u-w}

omit [DecidableEq J] in
theorem in_cloud {A : Finset (J → ℤ)} {x} (hx : x ∈ A) : vec x ∈ cloud A :=
  gen_mem (mem_image_of_mem _ hx)

omit [DecidableEq J] in
theorem cv_cloud (A : Finset (J → ℤ)) : Convex ℝ (cloud A) := convex_convexHull ℝ _

omit [DecidableEq J] in
theorem decreasing (A : Finset (J → ℤ)) : Antitone (dirs A) := by
  intro k l le v h
  obtain ⟨u,hu,w,hw,e⟩ := h
  let t := (2:ℝ)^(k+1)/2^(l+1)
  have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold t;positivity,
    (div_le_one (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (by omega))⟩
  refine ⟨_,(cv_cloud A).add_smul_sub_mem hw hu ht,w,hw,?_⟩
  rw [add_sub_cancel_left,← e,smul_comm t,smul_smul t]
  unfold t
  rw [div_mul_cancel₀ _ (by positivity)]

omit [DecidableEq J] in
theorem anchor {A : Finset (J → ℤ)} {x} (hx : x ∈ A)
    (same : ∀ y ∈ A, red (mesh J) y = red (mesh J) x)
    {a : J → ℤ} {Q : ℝ} {u w : J → ℝ} (hu : u ∈ cloud A) (hw : w ∈ cloud A)
    (e : (mesh J:ℝ) • (Q • vec a) = u-w) :
    ∃ b : J → ℤ, ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 →
      vec x + (Fintype.card J:ℝ) • (vec b + t • (Q • vec a)) ∈ cloud A := by
  obtain ⟨ι,fi,z,p,hz,ai,hp,hm,hpnt⟩ := eq_pos_convex_span_of_mem_convexHull
    (show w ∈ convexHull ℝ (↑(A.image vec) : Set (J → ℝ)) from hw)
  have hd : Fintype.card ι ≤ Fintype.card J + 1 :=
    ai.card_le_finrank_succ.trans (Nat.add_le_add_right
      ((Submodule.finrank_le _).trans (Module.finrank_pi _).le) _)
  have pick (i) : ∃ v : J → ℤ, (mesh J:ℝ) • vec v = z i - vec x := by
    obtain ⟨y,hy,eq⟩ := mem_image.mp (hz (Set.mem_range_self i))
    obtain ⟨v,hv⟩ := congr_vec (same y hy)
    refine ⟨v,?_⟩
    rw [← eq]
    ext j
    simp only [Pi.smul_apply,smul_eq_mul,vec,Pi.sub_apply]
    exact_mod_cast (hv j).symm
  choose v hv using pick
  refine ⟨∑ i, v i,fun t ht => ?_⟩
  let d := (Fintype.card J:ℝ)
  let n := (Fintype.card ι:ℝ)
  have eqb : (mesh J:ℝ) • vec (∑ i, v i) = (∑ i, z i) - n • vec x := by
    rw [show vec (∑ i, v i) = ∑ i, vec (v i) by ext j; simp [vec,sum_apply],
      smul_sum]
    simp_rw [hv]
    rw [sum_sub_distrib,sum_const,card_univ]
    ext j; simp [n,vec]
  have hh : n ≤ d+1 := by unfold n d;exact_mod_cast hd
  have pp (i) : p i ≤ 1 := by
    rw [← hm]
    exact single_le_sum (fun j _ => (hp j).le) (mem_univ i)
  let l := (d+1)⁻¹
  have hl : 0 < l := by unfold l d;positivity
  have hld : l*(d+1) = 1 := inv_mul_cancel₀ (by unfold d; positivity)
  let f : Option (Option ι) → J → ℝ := fun i => Option.elim i (vec x) (fun j => Option.elim j u z)
  let g : Option (Option ι) → ℝ := fun i => Option.elim i (l*(d+1-n))
    (fun j => Option.elim j (l*t) (fun k => l*(1-t*p k)))
  have hg (i) (_ : i ∈ univ) : 0 ≤ g i := by
    rcases i with _ | (_|i)
    · exact mul_nonneg hl.le (sub_nonneg.mpr hh)
    · exact mul_nonneg hl.le ht.1
    · exact mul_nonneg hl.le (sub_nonneg.mpr (by nlinarith [ht.2,ht.1,hp i,pp i]))
  have hf (i) (_ : i ∈ univ) : f i ∈ cloud A := by
    rcases i with _ | (_|i)
    · exact in_cloud hx
    · exact hu
    · exact gen_mem (hz (Set.mem_range_self i))
  have hsum : ∑ i, g i = 1 := by
    simp [g,Fintype.sum_option,← mul_sum,sum_sub_distrib,hm]
    unfold n at *
    linarith
  have eqs : ∑ i, g i • f i = vec x + d • (vec (∑ i, v i) + t • (Q • vec a)) := by
    simp only [Fintype.sum_option,g,f,Option.elim_none,Option.elim_some,mul_smul,
      sub_smul,one_smul,← smul_sum,sum_sub_distrib,hpnt]
    have ha : (mesh J:ℝ) = (d+1)*d := by simp [mesh,d,mul_comm]
    have ep : ∑ i, z i = ((d+1)*d) • vec (∑ i, v i) + n • vec x := by
      rw [← ha,eqb,sub_add_cancel]
    rw [ep,show u = ((d+1)*d) • (Q • vec a) + w by rw [← ha,e,sub_add_cancel]]
    conv_rhs => rw [← one_smul ℝ (vec x + d • _),← hld]
    module
  rw [← show d = (Fintype.card J:ℝ) from rfl,← eqs]
  exact (cv_cloud A).sum_mem hg hsum hf
end Body
