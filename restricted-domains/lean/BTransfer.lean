import FiniteMax
open Finset
open scoped Classical
noncomputable section
namespace Body
open Grid
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem mono_v {A B : Finset (J → ℝ)} (h : A ⊆ B) : vnum A ≤ vnum B := by
  obtain ⟨S,hs,hv,e⟩ := (vertex_max A).1
  rw [← e]
  exact (vertex_max B).2 S (Subset.trans hs h) hv

omit [DecidableEq J] in
theorem aff_le {A B : Finset (J → ℝ)} (L : (J → ℝ) ≃ₗ[ℝ] (J → ℝ)) (b : J → ℝ)
    (h : ∀ x ∈ A, b + L x ∈ B) : vnum A ≤ vnum B := by
  obtain ⟨S,hs,hv,e⟩ := (vertex_max A).1
  let f := fun x => b + L x
  have inj : Function.Injective f := fun _ _ he => L.injective (add_left_cancel he)
  rw [← e,← card_image_of_injective S inj]
  apply (vertex_max B).2
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact h _ (hs hx)
  intro y hy
  apply (outer_spec hy).mpr
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨a,ha⟩ := (outer_spec hx).mp (hv hx)
  obtain ⟨u,hu⟩ := represent ((form a).comp L.symm.toLinearMap)
  refine ⟨u,?_⟩
  intro z hz ne
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  simp only [← hu,LinearMap.comp_apply,LinearEquiv.coe_coe,f,map_add,LinearEquiv.symm_apply_apply]
  exact add_lt_add_right (ha w hw (fun he => ne (congrArg f he))) _

omit [DecidableEq J] in
theorem affine_grid {A : Finset (J → ℝ)} (L : (J → ℝ) ≃ₗ[ℝ] (J → ℝ)) (b : J → ℝ) :
    vnum (A.image (fun x => b + L x)) = vnum A := by
  refine le_antisymm (aff_le L.symm (-L.symm b) ?_) (aff_le L b (fun x hx => mem_image_of_mem _ hx))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  simpa [map_add] using hx

omit [DecidableEq J] in
theorem average_v (A P : Finset (J → ℝ)) (h : A ⊆ outer A) :
    A.card * P.card ≤ vnum P * (sums A P).card := by
  rw [← card_product]
  let f : (J → ℝ) × (J → ℝ) → (J → ℝ) := fun z => z.1+z.2
  apply card_le_mul_card_image_of_maps_to (f:=f) (fun z hz => mem_image_of_mem _ hz)
  intro t _
  let S := (A ×ˢ P).filter fun z => f z = t
  have inj : Set.InjOn Prod.snd (S : Set ((J → ℝ) × (J → ℝ))) := by
    intro x hx y hy e
    have ht : x.1+x.2 = y.1+y.2 := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    exact Prod.ext (add_right_cancel (ht.trans (congrArg (y.1 + ·) e.symm))) e
  change S.card ≤ vnum P
  rw [← card_image_of_injOn inj]
  apply (vertex_max P).2
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp hz).1).2
  intro x hx
  apply (outer_spec hx).mpr
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have az := (mem_product.mp (mem_filter.mp hz).1).1
  obtain ⟨a,ha⟩ := (outer_spec az).mp (h az)
  obtain ⟨b,hb⟩ := represent (-(form a))
  refine ⟨b,?_⟩
  intro y hy ne
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  have eq : z.1+z.2 = w.1+w.2 := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
  have lt := ha w.1 (mem_product.mp (mem_filter.mp hw).1).1
    (fun e => ne (add_left_cancel ((congrArg (· + z.2) e.symm).trans eq)))
  have he := congrArg (form a) eq
  rw [map_add,map_add] at he
  rw [← hb,← hb,LinearMap.neg_apply,LinearMap.neg_apply]
  linarith
end Body
