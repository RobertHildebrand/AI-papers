import Mathlib

namespace Equivariant

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma affineMap_combo (f : E →ᵃ[ℝ] F) (x y : E) (a b : ℝ) (hab : a+b=1) :
    f (a • x+b • y)=a • f x+b • f y := by
  have hform (z : E) : f z=f.linear z+f 0 := by
    exact congrFun f.decomp z
  rw [hform,hform x,hform y,map_add,map_smul,map_smul]
  have hc : a • f 0+b • f 0=f 0 := by rw [←add_smul,hab,one_smul]
  simp only [smul_add]
  rw [show a • f.linear x+a • f 0+(b • f.linear y+b • f 0)=
    (a • f.linear x+b • f.linear y)+(a • f 0+b • f 0) by abel,hc]

/-- A positive convex combination with a relative-interior point remains
in the relative interior. Proved by moving the affine hull to its direction
space, where Mathlib's ordinary-interior convexity lemma applies. -/
theorem convex_combo_intrinsicInterior {S : Set E} (hS : Convex ℝ S)
    {p y : E} (hp : p ∈ intrinsicInterior ℝ S) (hy : y ∈ S)
    (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hab : a+b=1) :
    a • p+b • y ∈ intrinsicInterior ℝ S := by
  obtain ⟨p',hp',hpp⟩ := mem_intrinsicInterior.mp hp
  letI : Nonempty (affineSpan ℝ S) := ⟨p'⟩
  let A := affineSpan ℝ S
  let y' : A := ⟨y,subset_affineSpan ℝ S hy⟩
  let e := AffineIsometryEquiv.vaddConst ℝ p'
  let f : A.direction →ᵃ[ℝ] E := A.subtype.comp e.toAffineEquiv.toAffineMap
  let T : Set A.direction := f ⁻¹' S
  have hT : Convex ℝ T := hS.affine_preimage f
  have hpi : e.symm p' ∈ interior T := by
    change e.symm p' ∈ interior (e.toHomeomorph ⁻¹' ((↑) ⁻¹' S))
    rw [←e.toHomeomorph.preimage_interior]
    simpa using hp'
  have hyi : e.symm y' ∈ T := by
    change (e (e.symm y') : E) ∈ S
    simpa using hy
  have hzi := hT.combo_interior_self_mem_interior hpi hyi ha hb hab
  have hzin : e (a • e.symm p'+b • e.symm y') ∈ interior ((↑) ⁻¹' S : Set A) := by
    change a • e.symm p'+b • e.symm y' ∈ interior (e.toHomeomorph ⁻¹' ((↑) ⁻¹' S)) at hzi
    rw [←e.toHomeomorph.preimage_interior] at hzi
    exact hzi
  refine mem_intrinsicInterior.mpr ⟨e (a • e.symm p'+b • e.symm y'),hzin,?_⟩
  change f (a • e.symm p'+b • e.symm y')=a • p+b • y
  rw [affineMap_combo f _ _ a b hab]
  have hf1 : f (e.symm p')=p := by
    change (e (e.symm p') : E)=p
    simpa using hpp
  have hf2 : f (e.symm y')=y := by
    change (e (e.symm y') : E)=y
    simp [y']
  rw [hf1,hf2]

/-- Equality along positive mixing parameters extends to the endpoint by
continuity. This is the boundary step in the all-fibers interval reduction. -/
lemma continuous_eq_at_zero_of_Ioc (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ t ∈ Set.Ioc (0:ℝ) 1, f t=g t) : f 0=g 0 := by
  have hc : IsClosed {t : ℝ | f t=g t} := isClosed_eq hf hg
  have hz : (0:ℝ) ∈ closure (Set.Ioc (0:ℝ) 1) := by
    rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨le_rfl,by norm_num⟩
  exact closure_minimal he hc hz

/-- Slice constancy at every relative-interior anchor implies constancy
on every projected fiber, including fibers meeting the boundary. -/
theorem convex_projected_fibers {S : Set E} (hS : Convex ℝ S)
    (p : E) (hp : p ∈ intrinsicInterior ℝ S) (P : E →ₗ[ℝ] F)
    (L : Submodule ℝ F) (u : F → ℝ) (hu : Continuous u)
    (hslices : ∀ r ∈ intrinsicInterior ℝ S,
      ∀ x ∈ P '' S, ∀ y ∈ P '' S,
        x-P r ∈ L → y-P r ∈ L → u x=u y) :
    ∀ x ∈ P '' S, ∀ y ∈ P '' S, x-y ∈ L → u x=u y := by
  intro x hx y hy hxy
  obtain ⟨v,hv,hvx⟩ := hx
  obtain ⟨w,hw,hwy⟩ := hy
  let a : ℝ → F := fun t => t • P p+(1-t) • x
  let b : ℝ → F := fun t => t • P p+(1-t) • y
  have ha : Continuous (u ∘ a) := hu.comp (by unfold a; fun_prop)
  have hb : Continuous (u ∘ b) := hu.comp (by unfold b; fun_prop)
  have he : ∀ t ∈ Set.Ioc (0:ℝ) 1, (u ∘ a) t=(u ∘ b) t := by
    intro t ht
    let r := t • p+(1-t) • v
    let s := t • p+(1-t) • w
    have hr : r ∈ intrinsicInterior ℝ S :=
      convex_combo_intrinsicInterior hS hp hv t (1-t) ht.1 (by linarith [ht.2]) (by ring)
    have hs : s ∈ S := hS (intrinsicInterior_subset hp) hw ht.1.le
      (by linarith [ht.2]) (by ring)
    have hPr : P r=a t := by simp [r,a,map_add,map_smul,hvx]
    have hPs : P s=b t := by simp [s,b,map_add,map_smul,hwy]
    have hdiff : b t-a t ∈ L := by
      have h := L.smul_mem (1-t) (L.neg_mem hxy)
      convert h using 1 <;> dsimp [a,b] <;> module
    exact hslices r hr (a t) ⟨r,intrinsicInterior_subset hr,hPr⟩
      (b t) ⟨s,hs,hPs⟩ (by rw [hPr,sub_self]; exact L.zero_mem)
      (by rwa [hPr])
  have h := continuous_eq_at_zero_of_Ioc (u ∘ a) (u ∘ b) ha hb he
  simpa [a,b] using h

end Equivariant
