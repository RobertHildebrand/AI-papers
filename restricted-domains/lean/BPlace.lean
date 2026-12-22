import BGrid
import BAnchor
open Finset
open scoped Classical
noncomputable section
namespace Body
open Grid
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]

theorem place (A : Finset (J → ℤ)) {x} (hx : x ∈ A)
    (same : ∀ y ∈ A, red (mesh J) y = red (mesh J) x)
    (hd : 0 < Fintype.card J)
    (a : J → J → ℤ) (w : J → ℕ)
    (ha : ∀ i, 0 < w i → a i ∈ dirs A (w i-1)) :
    ∃ b : J → ℤ, ∀ y ∈ gridZ a b (fun i => 2^w i), vec y ∈ cloud A := by
  let d := (Fintype.card J:ℝ)
  let q := fun i => 2^w i
  have aux (i) : ∃ b : J → ℤ, ∀ k : ℕ, k < q i →
      vec x + d • (vec b + (k:ℝ) • vec (a i)) ∈ cloud A := by
    by_cases h : 0 < w i
    · obtain ⟨u,hu,v,hv,e⟩ := ha i h
      rw [Nat.sub_add_cancel h] at e
      obtain ⟨b,hb⟩ := anchor hx same hu hv e
      refine ⟨b,fun k hk => ?_⟩
      have le : (k:ℝ) ≤ (2:ℝ)^w i := by exact_mod_cast hk.le
      have g := hb (k/((2:ℝ)^w i))
        ⟨by positivity,(div_le_one (by positivity)).mpr le⟩
      rw [smul_smul ((k:ℝ)/_),div_mul_cancel₀ _ (by positivity)] at g
      exact g
    have h0 : w i = 0 := by omega
    refine ⟨0,fun k hk => ?_⟩
    simp [q,h0] at hk
    simpa [hk,show vec (0:J → ℤ) = 0 by ext; simp [vec]] using in_cloud hx
  choose b hb using aux
  refine ⟨x+∑ i, b i,?_⟩
  intro y hy
  obtain ⟨z,_,rfl⟩ := mem_image.mp hy
  have dp : 0 < d := by unfold d; exact_mod_cast hd
  have hsum : ∑ _ : J, d⁻¹ = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul];exact mul_inv_cancel₀ dp.ne'
  have h := (cv_cloud A).sum_mem (fun (_ : J) _ => (inv_pos.mpr dp).le)
    hsum (fun i _ => hb i (z i).val (z i).isLt)
  simp only [smul_add,inv_smul_smul₀ dp.ne',sum_add_distrib] at h
  have h0 : (∑ _ : J, d⁻¹ • vec x) = vec x := by rw [← sum_smul,hsum,one_smul]
  rw [h0] at h
  convert h using 1
  ext j; simp [pointZ,vec,sum_apply,add_assoc]
end Body
