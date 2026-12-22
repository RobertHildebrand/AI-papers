import ENormal
import EStep
import EInner
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 2400000
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem matrix_narrow (b W : I → ℕ) (N M : ℕ)
    (hw : ∀ i, b i ≤ W i)
    (U : Set (Option I → ℝ)) (q : Option I → ℕ)
    (G E L : Option I → Option I → ℝ) (B : ℝ) (hb : 0 < B)
    (big : 1 ≤ ((Fintype.card (Option I):ℝ)*B)^2)
    (hm : (((Fintype.card (Option I):ℝ)*B)^2+1)^(Fintype.card (Option I)+1) ≤ M)
    (hg : ∀ i k, 0 ≤ G i k) (rg : ∀ i, ∃ k, q k = sides W N i ∧ 1 ≤ G i k)
    (he : ∀ i k, |E i k| ≤ B ∧ (E i k ≠ 0 → q k ≤ sides b N i))
    (hl : ∀ h i, |L h i| ≤ B ∧ (L h i ≠ 0 → sides W N i ≤ sides W N h))
    (data : ∀ s ∈ intrinsicInterior ℝ U, ∃ r : Option I → ℝ, (∀ i, 0 < r i) ∧
      (∀ i, s i = ∑ h, L h i*r h) ∧ (∀ k, ∑ h, G h k*r h = ∑ j, E j k*s j)) :
    narrow U b W N M := by
  intro s hs i hi
  obtain ⟨r,hr,es,et⟩ := data s hs
  have pw (j : Option I) : sides b N j ≤ sides W N j := by
    cases j with
    | none => exact le_rfl
    | some j => exact hw j
  have step := coefficient_step _ _ q G E L s r B hb hg rg he hl hr es et
  obtain ⟨j,hj,ej,pj,ub⟩ := destination _ _ s _ big pw (fun j _ => step j) (some i) hi
  exact ⟨j,hj,ej,pj,ub.trans (mul_le_mul_of_nonneg_right hm pj.le)⟩

variable {J T : Type} [Fintype J] [Fintype T]
theorem finite_cover (D : Set (J → ℝ)) (U : T → Set (J → ℝ)) (S : Finset (J → ℝ))
    (cover : ∀ r ∈ intrinsicInterior ℝ D, ∃ i, r ∈ closure (rays (U i)))
    (inside : ∀ i, intrinsicInterior ℝ (U i) ⊆ closure (rays D)) [Nonempty T] :
    ∃ i, (∀ j, cap (U j) S ≤ cap (U i) S) ∧ cap (U i) S ≤ cap D S ∧
        cap D S ≤ cap (U i) S * Fintype.card T := by
  obtain ⟨i,_,mx⟩ := exists_max_image univ (fun j => cap (U j) S) univ_nonempty
  refine ⟨i,fun j => mx j (mem_univ _),?_,?_⟩
  · obtain ⟨B,sub,w,e⟩ := best (U i) S
    rw [← e]
    apply cap_le sub
    apply (closure_wins _ _).mpr
    intro x hx
    obtain ⟨r,hr,lt⟩ := w x hx
    exact ⟨r,inside i hr,lt⟩
  obtain ⟨B,sub,w,e⟩ := best D S
  choose! r hr lt using w
  choose! tag htag using fun x (hx : x ∈ B) => cover _ (hr x hx)
  rw [← e,← card_univ]
  apply card_le_mul_card_image_of_maps_to (f:=tag) (fun _ _ => mem_univ _)
  intro j hj
  apply le_trans _ (mx j hj)
  apply cap_le ((filter_subset _ _).trans sub)
  apply (closure_wins _ _).mpr
  intro x hx
  obtain ⟨hb,he⟩ := mem_filter.mp hx
  refine ⟨r x,he ▸ htag x hb,?_⟩
  intro y hy
  exact lt x hb y (mem_filter.mp hy).1
end Sector
