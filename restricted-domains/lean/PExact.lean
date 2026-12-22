import PCap
import PDomain
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Param
open Grid Body
set_option maxHeartbeats 1200000
variable {J N : Type} [Fintype J] [Fintype N]

def rep (c : J → N → ℤ) (x : N → ℝ) : J → ℝ := fun j => form (vec (c j)) x

theorem eval_rep (c : J → N → ℤ) (x : N → ℝ) (t : J → ℝ) :
    evalObj c t x = form t (rep c x) := by
  rw [param_form]
  change (∑ i, rep c x i * t i) = ∑ i, t i * rep c x i
  simp_rw [mul_comm]

theorem region_upper (c : J → N → ℤ) (D : Set (J → ℝ))
    {A : Finset (N → ℝ)} (hn : A.Nonempty) :
    (criticalRegions A c D).ncard ≤ cap D (A.image (rep c)) := by
  rw [regions_equal]
  let R := critical A c D
  have fin : R.Finite := critical_finite hn c D
  choose! x hx hf using fun F (hF : F ∈ R) => (critical_rep hn hF).choose_spec.2.2
  let f := fun F => rep c (x F)
  let B := fin.toFinset.image f
  have sep (F) (hF : F ∈ R) :
      ∃ t ∈ intrinsicInterior ℝ D, ∀ G ∈ R, F ≠ G → form t (f G) < form t (f F) := by
    obtain ⟨t,ht,e⟩ := hF.2
    refine ⟨t,inside (fun _ h => h.1) hF.1 ht,?_⟩
    intro G hG ne
    have m : x F ∈ optimal A c t := e.symm ▸ hf F hF
    change form t (rep c (x G)) < form t (rep c (x F))
    rw [← eval_rep,← eval_rep]
    by_contra! h
    have hgf : x G ∈ F := by
      rw [← e]
      exact ⟨gen_mem (hx G hG),fun y hy => (m.2 y hy).trans h⟩
    exact ne (common_opt hF hG hgf (hf G hG))
  have ub : R.ncard ≤ B.card := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn f _ _ B.finite_toSet
    · exact fun F hF => mem_image_of_mem _ (fin.mem_toFinset.mpr hF)
    · intro F hF G hG he
      obtain ⟨t,_,h⟩ := sep F hF
      by_contra ne
      exact (h G hG ne).ne (congrArg (form t) he.symm)
  refine ub.trans (cap_le ?_ ?_)
  · intro y hy
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem _ (hx F (fin.mem_toFinset.mp hF))
  · intro y hy
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hy
    obtain ⟨t,ht,h⟩ := sep F (fin.mem_toFinset.mp hF)
    refine ⟨t,ht,?_⟩
    intro z hz ne
    obtain ⟨G,hG,rfl⟩ := mem_image.mp hz
    exact h G (fin.mem_toFinset.mp hG) (fun e => ne (congrArg f e))

theorem realize (c : J → N → ℤ) (D : Set (J → ℝ))
    (U : Set (N → ℝ)) {B : Finset (J → ℝ)}
    (hn : B.Nonempty) (hw : wins D B)
    (lift : ∀ y ∈ B, ∃ x ∈ U, rep c x = y) :
    ∃ A : Finset (N → ℝ), A.Nonempty ∧ (∀ x ∈ A, x ∈ U) ∧
      A.image (rep c) = B ∧ B.card ≤ (criticalRegions A c D).ncard := by
  choose! g hg eq using lift
  let A := B.image g
  have ha : A.Nonempty := hn.image _
  refine ⟨A,ha,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hg _ hy
  · ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      rwa [eq _ hz]
    · intro hy
      exact mem_image.mpr ⟨g y,mem_image_of_mem _ hy,eq y hy⟩
  · rw [regions_equal,← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (fun y => {g y}) _ _ (critical_finite ha c D)
    · intro y hy
      obtain ⟨t,ht,h⟩ := hw _ hy
      apply strict_region ht (mem_image_of_mem _ hy)
      intro x hx ne
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      rw [eval_rep,eval_rep,eq z hz,eq y hy]
      exact h z hz (fun e => ne (congrArg g e))
    · intro y hy z hz he
      have h : g y = g z := Set.singleton_injective he
      exact (eq y hy).symm.trans ((congrArg (rep c) h).trans (eq z hz))

theorem fixed_exact (c : J → N → ℤ) (D : Set (J → ℝ))
    (hd : (intrinsicInterior ℝ D).Nonempty)
    (U : Set (N → ℝ)) (S : Finset (J → ℝ)) (hn : S.Nonempty)
    (im : ∀ y, y ∈ S ↔ ∃ x ∈ U, rep c x = y) :
    ∃ A : Finset (N → ℝ), A.Nonempty ∧ (∀ x ∈ A, x ∈ U) ∧
      (criticalRegions A c D).ncard = cap D S ∧
      ∀ B : Finset (N → ℝ), B.Nonempty → (∀ x ∈ B, x ∈ U) →
        (criticalRegions B c D).ncard ≤ cap D S := by
  have ub (B : Finset (N → ℝ)) (hb : B.Nonempty) (su : ∀ x ∈ B, x ∈ U) :
      (criticalRegions B c D).ncard ≤ cap D S := by
    refine (region_upper c D hb).trans (cap_mono D ?_)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (im _).mpr ⟨x,su x hx,rfl⟩
  obtain ⟨B,sub,w,e⟩ := best D S
  have pos := cap_pos hd hn
  rw [← e] at pos
  obtain ⟨A,ha,hu,_,lo⟩ := realize c D U (card_pos.mp pos) w (fun y hy => (im y).mp (sub hy))
  exact ⟨A,ha,hu,(ub A ha hu).antisymm (e.ge.trans lo),ub⟩
end Param
