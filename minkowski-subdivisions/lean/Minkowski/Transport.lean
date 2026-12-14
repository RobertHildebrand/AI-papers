import Minkowski.Facets
open scoped Pointwise
namespace Minkowski
variable {ι : Type*} {P : Set (Set (Vec ι))} (e : Vec ι ≃ₗ[ℝ] Vec ι)

def changeCoords (P : Set (Set (Vec ι))) := (fun C => e '' C) '' P

theorem undo (P : Set (Set (Vec ι))) : changeCoords e.symm (changeCoords e P) = P := by
  simp [changeCoords,Set.image_image]

theorem change_add (h : AddClosed P) : AddClosed (changeCoords e P) := by
  rintro _ ⟨I,hi,rfl⟩ _ ⟨J,hj,rfl⟩
  rw [← Set.image_add]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨C,hc,p,s⟩ := h I hi J hj x hx
  exact ⟨_,⟨C,hc,rfl⟩,Set.mem_image_of_mem _ p,Set.image_mono s⟩

theorem change_group (h : GroupProperty P) : GroupProperty (changeCoords e P) := by
  refine ⟨⟨_,h.1,by simp⟩,?_,change_add e h.2.2⟩
  rintro _ ⟨C,hc,rfl⟩
  exact ⟨_,h.2.1 _ hc,Set.image_neg e C⟩

theorem change_vertex {x : Vec ι} (h : x ∈ vertices P) : e x ∈ vertices (changeCoords e P) :=
  ⟨{x},h,Set.image_singleton⟩

theorem change_mix (x y : Vec ι) (t : ℝ) : e (mix x y t) = mix (e x) (e y) t := by
  simp [mix]

theorem change_edge {d : Vec ι} (h : EdgeVector P d) : EdgeVector (changeCoords e P) (e d) := by
  obtain ⟨u,hu,hv,c⟩ := h
  refine ⟨e u,change_vertex e hu,by simpa using change_vertex e hv,_,c,?_⟩
  ext z
  constructor
  · rintro ⟨_,⟨t,l,r,rfl⟩,rfl⟩
    exact ⟨t,l,r,by simp⟩
  · rintro ⟨t,l,r,rfl⟩
    exact ⟨_,⟨t,l,r,rfl⟩,by simp⟩

theorem image_iff {C : Set (Vec ι)} {x : Vec ι} : e x ∈ e '' C ↔ x ∈ C :=
  ⟨by rintro ⟨y,h,eq⟩; rwa [← e.injective eq], Set.mem_image_of_mem e⟩

theorem change_carrier (x : Vec ι) :
    carried (changeCoords e P) (e x) = e '' carried P x := by
  ext y
  obtain ⟨y,rfl⟩ := e.surjective y
  rw [image_iff e]
  constructor
  · intro h C hc p
    exact (image_iff e).mp
      (h _ ⟨C,hc,rfl⟩ (Set.mem_image_of_mem e p))
  · rintro h _ ⟨C,hc,rfl⟩ p
    exact Set.mem_image_of_mem e (h C hc ((image_iff e).mp p))

variable [Fintype ι] [DecidableEq ι]
theorem expand (x : Vec ι) : x = ∑ i, x i • spike i 1 := by
  funext j
  simp [Finset.sum_apply,spike]

theorem coord_bound (B : Vec ι) : ∃ T : Vec ι, ∀ x : Vec ι, (∀ i, |x i| ≤ B i) →
    ∀ i, |e x i| ≤ T i := by
  refine ⟨fun j => ∑ i, B i * |e (spike i 1) j|,fun x b j => ?_⟩
  conv_lhs => rw [expand x,map_sum,Finset.sum_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (b i) (abs_nonneg _)

theorem form_change (a : Vec ι) : ∃ b : Vec ι, ∀ x, lin b (e x) = lin a x := by
  refine ⟨fun i => lin a (e.symm (spike i 1)),fun x => ?_⟩
  suffices h : ∀ y, lin (fun i => lin a (e.symm (spike i 1))) y = lin a (e.symm y) by
    simpa using h (e x)
  intro y
  conv_rhs => rw [expand y,map_sum]
  simp only [lin,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring
end Minkowski

namespace Minkowski
variable {ι : Type*} {P : Set (Set (Vec ι))} (e : Vec ι ≃ₗ[ℝ] Vec ι)

theorem change_convex {C : Set (Vec ι)} (h : SegConvex C) : SegConvex (e '' C) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t l r
  exact ⟨_,h _ hx _ hy t l r,change_mix e x y t⟩

theorem change_hull {C : Set (Vec ι)} {x : Vec ι} (h : Hull (C ∩ vertices P) x) :
    Hull ((e '' C) ∩ vertices (changeCoords e P)) (e x) := by
  induction h with
  | base a => exact .base ⟨Set.mem_image_of_mem e a.1,change_vertex e a.2⟩
  | combine _ _ l r a b => rw [change_mix]; exact .combine a b l r

variable [Fintype ι] [DecidableEq ι]
theorem change_data (D : ComplexData P) : ComplexData (changeCoords e P) := by
  constructor
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨C,h,p⟩ := D.cover x
    exact ⟨_,⟨C,h,rfl⟩,Set.mem_image_of_mem _ p⟩
  · rintro _ ⟨C,hC,rfl⟩ _ ⟨B,hB,rfl⟩ ⟨_,⟨x,p,rfl⟩,q⟩
    exact ⟨_,D.meet C hC B hB ⟨x,p,(image_iff e).mp q⟩,Set.image_inter e.injective⟩
  · rintro _ ⟨C,hC,rfl⟩ _ ⟨B,hB,rfl⟩ _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t l r p
    rw [← change_mix,image_iff] at p
    exact Set.mem_image_of_mem _ (D.face _ hC _ hB _ hx _ hy t l r p)
  · rintro _ ⟨C,hC,rfl⟩
    obtain ⟨B,b⟩ := D.bounded _ hC
    obtain ⟨T,s⟩ := coord_bound e B
    exact ⟨T,by rintro _ ⟨x,p,rfl⟩; exact s _ (b _ p)⟩
  · intro B
    obtain ⟨T,s⟩ := coord_bound e.symm B
    apply ((D.finite T).image (fun C => e '' C)).subset
    rintro _ ⟨⟨C,hC,rfl⟩,_,⟨x,p,rfl⟩,b⟩
    exact ⟨C,⟨hC,x,p,by simpa using s _ b⟩,rfl⟩
  · rintro _ ⟨C,hC,rfl⟩
    exact (D.inhabited _ hC).image _
  · rintro _ ⟨C,hC,rfl⟩
    exact change_convex e (D.convex _ hC)
  · rintro _ ⟨C,hC,rfl⟩ _ ⟨x,hx,rfl⟩
    exact change_hull e (D.hull _ hC _ hx)

theorem change_geometry (D : ComplexData P) (A : FacetPresentation P) :
    Geometry (changeCoords e P) := by
  have T := change_data e D
  refine ⟨T.convex,T.face,T.carrier,T.realized,?_⟩
  rintro _ ⟨C,hC,rfl⟩ y out
  obtain ⟨y,rfl⟩ := e.surjective y
  obtain ⟨a,v,⟨hv,B,hB,p,tight,span⟩,cut,gt⟩ :=
    (D.geometry A).separates C hC y (fun h => out (Set.mem_image_of_mem _ h))
  obtain ⟨b,eq⟩ := form_change e a
  refine ⟨b,e v,⟨change_vertex e hv,_,⟨B,hB,rfl⟩,Set.mem_image_of_mem _ p,?_,?_⟩,?_,by rwa [eq,eq]⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [eq,eq,tight _ hx]
  · intro z hz
    obtain ⟨x,rfl⟩ := e.surjective z
    change lin b (e x) = 0 at hz
    rw [eq] at hz
    have h := span x hz
    clear hz
    induction h using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u,⟨q,r⟩,rfl⟩ := hw
      exact Submodule.subset_span ⟨_,⟨Set.mem_image_of_mem _ q,change_vertex e r⟩,(map_sub e u v).symm⟩
    | zero => simp
    | add _ _ _ _ l r => rw [map_add]; exact Submodule.add_mem _ l r
    | smul t _ _ h => rw [map_smul]; exact Submodule.smul_mem _ t h
  · rintro _ ⟨x,hx,rfl⟩
    rw [eq,eq]
    exact cut _ hx
end Minkowski
