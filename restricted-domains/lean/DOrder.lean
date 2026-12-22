import DResult
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I]

open Filter Topology
variable {J : Type} [Fintype J]

def flank (j : J) : Set (Option J → ℝ) :=
  {t | 1 ≤ t none ∧ (fun i => t (some i)) ∈ cube j}

def pair (s : ℝ) (y : J → ℝ) : Option J → ℝ
  | none => s
  | some i => y i

theorem pair_form (t : Option J → ℝ) (s : ℝ) (y : J → ℝ) :
    form t (pair s y) = t none * s + form (fun i => t (some i)) y := by
  change (∑ i, t i * pair s y i) = _
  rw [Fintype.sum_option]
  rfl

theorem flank_in (j : J) (t : J → ℝ) (s : ℝ) (hs : 1 < s) (ht : t ∈ intrinsicInterior ℝ (cube j)) :
    pair s t ∈ intrinsicInterior ℝ (flank j) := by
  let D := flank j
  let z := pair s t
  have hz : z ∈ D := ⟨hs.le,intrinsicInterior_subset ht⟩
  let p : affineSpan ℝ D := ⟨z,subset_affineSpan ℝ D hz⟩
  let L : (Option J → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun x i => x (some i)
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  have img : affineSpan ℝ D ≤ (affineSpan ℝ (cube j)).comap L.toAffineMap := by
    rw [affineSpan_le]
    exact fun x hx => subset_affineSpan ℝ _ hx.2
  let g : affineSpan ℝ D → affineSpan ℝ (cube j) := fun x => ⟨L x.val,img x.property⟩
  have cg : Continuous g :=
    (L.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  have cs : Continuous (fun x : affineSpan ℝ D => x.val none) :=
    (continuous_apply none).comp continuous_subtype_val
  obtain ⟨v,hv,ev⟩ := mem_intrinsicInterior.mp ht
  have ep : g p = v := Subtype.ext ev.symm
  have hw : ∀ᶠ x : affineSpan ℝ D in 𝓝 p, L x.val ∈ cube j := by
    have hh : ∀ᶠ y : affineSpan ℝ (cube j) in 𝓝 (g p), y.val ∈ cube j := by
      rw [ep]
      exact mem_interior_iff_mem_nhds.mp hv
    exact cg.continuousAt.eventually hh
  have h1 : ∀ᶠ x : affineSpan ℝ D in 𝓝 p, 1 < x.val none :=
    cs.continuousAt.eventually (eventually_gt_nhds hs)
  exact mem_intrinsicInterior.mpr ⟨p,mem_interior_iff_mem_nhds.mpr
    ((h1.and hw).mono fun _ h => ⟨h.1.le,h.2⟩),rfl⟩

omit [Fintype J] in
theorem project_in (j : J) (t : Option J → ℝ) (ht : t ∈ intrinsicInterior ℝ (flank j)) :
    (fun i => t (some i)) ∈ intrinsicInterior ℝ (cube j) := by
  let D := cube j
  have h := intrinsicInterior_subset ht
  let z := fun i => t (some i)
  let p : affineSpan ℝ D := ⟨z,subset_affineSpan ℝ D h.2⟩
  let L : (J → ℝ) →ᵃ[ℝ] (Option J → ℝ) :=
    { toFun := fun x => pair (t none) x
      linear := { toFun := fun x => pair 0 x
                  map_add' := by intro x y; ext i;cases i <;> simp [pair]
                  map_smul' := by intro c x;ext i;cases i <;> simp [pair] }
      map_vadd' := by intro x y;ext i;cases i <;> simp [pair] }
  have img : affineSpan ℝ D ≤ (affineSpan ℝ (flank j)).comap L := by
    rw [affineSpan_le]
    exact fun x hx => subset_affineSpan ℝ (flank j) (show L x ∈ flank j from ⟨h.1,hx⟩)
  let g : affineSpan ℝ D → affineSpan ℝ (flank j) := fun x => ⟨L x.val,img x.property⟩
  have hc : Continuous (fun x => L x) := by
    apply continuous_pi
    intro i;cases i with
    | none => exact continuous_const
    | some i => exact continuous_apply i
  have cg : Continuous g := (hc.comp continuous_subtype_val).subtype_mk _
  obtain ⟨v,hv,ev⟩ := mem_intrinsicInterior.mp ht
  have ep : g p = v := by
    apply Subtype.ext
    rw [ev]
    ext i;cases i <;> rfl
  have hw : ∀ᶠ x : affineSpan ℝ D in 𝓝 p, L x.val ∈ flank j := by
    have hh : ∀ᶠ y : affineSpan ℝ (flank j) in 𝓝 (g p), y.val ∈ flank j := by
      rw [ep]
      exact mem_interior_iff_mem_nhds.mp hv
    exact cg.continuousAt.eventually hh
  exact mem_intrinsicInterior.mpr ⟨p,mem_interior_iff_mem_nhds.mpr (hw.mono fun _ h => h.2),rfl⟩
end Sector
