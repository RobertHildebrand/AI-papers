import Pivot
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {N : Type}
inductive ChainFace (A : Finset (N → ℝ)) : Finset (N → ℝ) → Prop
  | start : ChainFace A A
  | cut {F} (prev : ChainFace A F) (f : Obj N) (x) (hx : x ∈ F)
      (top : ∀ y ∈ F, f y ≤ f x) : ChainFace A (topSet F f x)

def EdgePair (A : Finset (N → ℝ)) (x y : N → ℝ) :=
  x ≠ y ∧ ∃ F, ChainFace A F ∧ x ∈ F ∧ y ∈ F ∧
    ∀ z ∈ F, ∃ t : ℝ, z-x = t • (y-x)

set_option maxHeartbeats 1000000
theorem extract_edge (A F : Finset (N → ℝ)) (g : Obj N) (hf : ChainFace A F)
    (mix : ∃ x ∈ F, ∃ y ∈ F, g x < g y) :
    ∃ x ∈ F, ∃ y ∈ F, g x < g y ∧ EdgePair A x y := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    obtain ⟨a,ha,b,hb,hab⟩ := mix
    obtain ⟨v,hv,hm⟩ := exists_min_image F g ⟨a,ha⟩
    by_cases line : ∀ h : Obj N, ∃ r : ℝ, ∀ z ∈ F, (h+r • g) z = (h+r • g) a
    · refine ⟨a,ha,b,hb,hab,fun e => hab.ne (congrArg g e),F,hf,ha,hb,?_⟩
      intro z hz
      refine ⟨(g z-g a)/(g b-g a),?_⟩
      funext i
      obtain ⟨r,hr⟩ := line (LinearMap.proj i)
      have ez := hr z hz
      have eb := hr b hb
      simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.proj_apply,
        smul_eq_mul] at ez eb
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      have h0 := sub_pos.mpr hab
      rw [div_mul_eq_mul_div,eq_div_iff h0.ne']
      linear_combination (g b-g a)*ez - (g z-g a)*eb
    push Not at line
    obtain ⟨h,hn⟩ := line
    obtain ⟨x,hx,mx⟩ := exists_max_image (topSet F g v) h
      ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
    obtain ⟨hx',xe⟩ := mem_filter.mp hx
    obtain ⟨r,top,y,hy,lt,eq⟩ := first_contact F h g (x:=x)
      ⟨b,hb,by rw [xe];exact lt_of_le_of_lt (hm a ha) hab⟩
      (fun z hz e => mx z (mem_filter.mpr ⟨hz,e.trans xe⟩))
      (fun _ _ _ z hz e => False.elim ((hm z hz).not_gt (e.trans_eq xe)))
    let T := topSet F (h+r • g) x
    have sub : T ⊆ F := filter_subset _ _
    have ss : T ⊂ F := by
      refine ⟨sub,fun hh => ?_⟩
      obtain ⟨z,hz,ne⟩ := hn r
      exact ne ((mem_filter.mp (hh hz)).2.trans (mem_filter.mp (hh ha)).2.symm)
    obtain ⟨j,hj,k,hk,less,ed⟩ := ih T ss (.cut hf _ x hx' top)
      ⟨x,mem_filter.mpr ⟨hx',rfl⟩,y,mem_filter.mpr ⟨hy,eq⟩,lt⟩
    exact ⟨j,sub hj,k,sub hk,less,ed⟩
end Grid
