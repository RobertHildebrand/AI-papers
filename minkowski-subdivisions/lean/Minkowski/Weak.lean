import Minkowski.Classification
open scoped Pointwise
namespace Minkowski
variable {ι : Type*} [Fintype ι] {P : Set (Set (Vec ι))}

def EdgeVector (P : Set (Set (Vec ι))) (d : Vec ι) :=
  ∃ u ∈ vertices P, u+d ∈ vertices P ∧
    {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u + t • d = x} ∈ P

/-- A dimension-free encoding of sufficient low-dimensional tests. The
proper span L is contained in the kernel of a nonconstant form. In the
last clause, the second factor misses a direction of L. -/
structure Weak (P : Set (Set (Vec ι))) : Prop where
  points : Closed (vertices P)
  shift : ∀ v ∈ vertices P, ∀ C ∈ P, ∀ a : Vec ι, (∃ w, lin a w ≠ 0) →
    ∀ b : ℝ, (∀ x ∈ C, lin a x = b) → Tiled P ({v} + C)
  pair : ∀ I ∈ P, ∀ J ∈ P, ∀ (a d : Vec ι), (∃ w, lin a w ≠ 0) →
    lin a d = 0 → I ⊆ (↑(Submodule.span ℝ {d}) : Set (Vec ι)) →
    ∀ L : Submodule ℝ (Vec ι), d ∉ L → (∀ x ∈ L, lin a x = 0) →
    J ⊆ (↑L : Set (Vec ι)) → Tiled P (I + J)

/-- Ordinary supporting-plane data for sums. No closure of sums under
the subdivision is included. The cut is tight at a sum of vertices
and its direction is spanned by edge directions of the complex. -/
def SumFacets (P : Set (Set (Vec ι))) :=
  ∀ I ∈ P, ∀ J ∈ P, ∀ y ∉ I + J, ∃ a u v : Vec ι,
    u ∈ vertices P ∧ v ∈ vertices P ∧ (∀ z ∈ I + J, lin a z ≤ lin a (u+v)) ∧
    lin a (u+v) < lin a y ∧ ∃ s : Finset (Vec ι),
    (∀ d ∈ s, EdgeVector P d) ∧ (↑(Submodule.span ℝ (s : Set (Vec ι))) : Set (Vec ι)) = Wall a

theorem lin_scale (a d : Vec ι) (t : ℝ) : lin a (t • d) = t*lin a d := by
  unfold lin
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem all_weak (A : AddClosed P) : Weak P :=
  ⟨add_vertices A,fun _ hv _ hc _ _ _ _ => A _ hv _ hc,
    fun _ hi _ hj _ _ _ _ _ _ _ _ _ => A _ hi _ hj⟩

variable (F : (0 : Vec ι) ∈ vertices P ∧ ∀ v ∈ vertices P, -v ∈ vertices P) (W : Weak P)
include F W
theorem weak_line {d a : Vec ι} (hd : EdgeVector P d) (z : lin a d = 0)
    (nz : ∃ w, lin a w ≠ 0) :
    Tiled P (↑(Submodule.span ℝ {d}) : Set (Vec ι)) := by
  obtain ⟨u,hu,hv,he⟩ := hd
  obtain ⟨zero,inv⟩ := F
  have dv : d ∈ vertices P := by simpa using W.points _ (inv _ hu) _ hv
  intro x hx
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
  have whole (n : ℤ) : (n:ℝ) • d ∈ vertices P := by
    cases n with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast,Int.cast_natCast]
      exact W.points.times zero dv m
    | negSucc m =>
      rw [Int.cast_negSucc,neg_smul]
      exact inv _ (W.points.times zero dv (m+1))
  let v := (⌊t⌋:ℝ) • d + -u
  have h := W.shift v (W.points _ (whole _) _ (inv _ hu)) _ he a nz (lin a u) (by
    rintro _ ⟨c,_,_,rfl⟩
    rw [lin_add,lin_scale,z,mul_zero,add_zero])
  have e (c : ℝ) : v + (u + c • d) = ((⌊t⌋:ℝ)+c) • d := by
    unfold v
    rw [add_smul]; abel
  obtain ⟨C,hC,p,s⟩ := h (t • d) ⟨v,rfl,_,⟨Int.fract t,Int.fract_nonneg t,
    (Int.fract_lt_one t).le,rfl⟩,(e _).trans (by rw [add_comm,Int.fract_add_floor])⟩
  refine ⟨C,hC,p,fun y hy => ?_⟩
  obtain ⟨w,hw,_,⟨c,_,_,rfl⟩,rfl⟩ := s hy
  change w = v at hw
  subst w
  exact Submodule.mem_span_singleton.mpr ⟨_,(e c).symm⟩

theorem weak_span (a : Vec ι) (nz : ∃ w, lin a w ≠ 0) (s : Finset (Vec ι))
    (edges : ∀ d ∈ s, EdgeVector P d)
    (sub : ∀ x ∈ Submodule.span ℝ (s : Set (Vec ι)), lin a x = 0) :
    Tiled P (↑(Submodule.span ℝ (s : Set (Vec ι))) : Set (Vec ι)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty,Submodule.span_empty]
    have e : (↑(⊥ : Submodule ℝ (Vec ι)) : Set (Vec ι)) = {0} := by ext; simp
    rw [e,point]
    exact (F).1
  | @insert d s _ ih =>
    rw [Finset.coe_insert] at sub ⊢
    let L := Submodule.span ℝ (s : Set (Vec ι))
    have sl : ∀ x ∈ L, lin a x = 0 :=
      fun x hx => sub x (Submodule.span_mono (Set.subset_insert _ _) hx)
    have t := ih (fun x hx => edges x (Finset.mem_insert_of_mem hx)) sl
    by_cases h : d ∈ L
    · rw [Submodule.span_insert_eq_span h]; exact t
    have z := sub d (Submodule.subset_span (Set.mem_insert _ _))
    have line := weak_line F W (edges _ (Finset.mem_insert_self _ _)) z nz
    intro x hx
    obtain ⟨c,u,hu,rfl⟩ := Submodule.mem_span_insert.mp hx
    obtain ⟨I,hi,p,si⟩ := line (c • d) (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)
    obtain ⟨J,hj,q,sj⟩ := t u hu
    obtain ⟨C,hc,r,sc⟩ := W.pair I hi J hj a d nz z si L h sl sj _ ⟨_,p,_,q,rfl⟩
    refine ⟨C,hc,r,fun y hy => ?_⟩
    obtain ⟨w,hw,b,hb,rfl⟩ := sc hy
    rw [Submodule.span_insert]
    exact Submodule.mem_sup.mpr ⟨_,si hw,_,sj hb,rfl⟩

theorem weak_group_add (H : Geometry P) (sum : SumFacets P) : AddClosed P := by
  intro I hi J hj x hx
  refine ⟨carried P x,H.carrier x,fun _ _ p => p,?_⟩
  intro y hy
  by_contra out
  obtain ⟨a,u,v,hu,hv,bound,gt,s,edges,wall⟩ := sum I hi J hj y out
  have nz : ∃ w, lin a w ≠ 0 := ⟨y-(u+v),by rw [lin_sub]; linarith⟩
  have tile : Tiled P (Wall a) := by
    rw [← wall]
    apply weak_span F W a nz s edges
    intro w hw
    exact (show w ∈ Wall a by rw [← wall]; exact hw)
  have lev : Tiled P {w | lin a w = lin a (u+v)} := by
    intro w hw
    have diff : w-(u+v) ∈ Wall a := by
      change lin a (w-(u+v)) = 0
      exact (lin_sub _ _ _).trans (sub_eq_zero.mpr hw)
    obtain ⟨C,hc,p,sc⟩ := tile _ diff
    obtain ⟨D,hd,q,sd⟩ := W.shift _ (W.points _ hu _ hv) C hc a nz 0
      (fun _ h => sc h) w ⟨_,rfl,_,p,add_sub_cancel _ _⟩
    refine ⟨D,hd,q,fun z hz => ?_⟩
    obtain ⟨r,hr,b,hb,rfl⟩ := sd hz
    change r = u+v at hr
    subst r
    change lin a (u+v+b) = _
    rw [lin_add,show lin a b = 0 from sc hb,add_zero]
  apply gt.not_ge
  exact no_cross H hy (lin a) (by intro t; unfold mix; rw [lin_add,lin_scale,lin_sub]) _ lev (bound x hx)

omit F W
variable [LinearOrder ι]
theorem weak_to_add (G : Frame P) (w : Weak P) (H : Geometry P) (sum : SumFacets P) :
    AddClosed P :=
  weak_group_add (vertex_group w.points G.finite G.gen G.nonempty) w H sum

theorem weak_classification (F : Frame P) (H : Geometry P) (sum : SumFacets P) :
    Weak P ↔ ∃ E : Set (Pair ι), Matching E ∧ P = ProductGrid E :=
  (show Weak P ↔ AddClosed P from ⟨fun w => weak_to_add F w H sum,all_weak⟩).trans
    (classification F H)
end Minkowski
