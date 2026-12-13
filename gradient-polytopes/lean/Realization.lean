import Cells
import Lattice
open Filter Topology Set
noncomputable section
namespace Slope
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {L : AddSubgroup V} {K : AddSubgroup W} {b : V} {k : ℕ} {g : Forms V k}
theorem latticeSparse (n : ℕ) : Sparse (lattice n) := by
  intro R
  let S := (fun z : ℤ => (z : ℝ)) '' Icc ⌊-R⌋ ⌊R⌋
  have fin : S.Finite := (finite_Icc _ _).image _
  apply (Set.Finite.pi' (t := fun _ : Fin n => S) (fun _ => fin)).subset
  intro x hx i
  obtain ⟨m,e⟩ := hx.1 i
  have a := (norm_le_pi_norm x i).trans hx.2
  rw [Real.norm_eq_abs,e,abs_le] at a
  exact ⟨m,⟨by simpa using Int.floor_mono a.1,by simpa using Int.floor_mono a.2⟩,e.symm⟩

theorem background {a : W} {u : W → ℝ} {B : Set (W →ₗ[ℝ] ℝ)}
    (J : V →ₗ[ℝ] W) (z : ∀ v ∈ L, J v ∈ K)
    (m : MinimalValid K a u) (tu : Templates u B) (α : ℝ) (pa : 0 < α)
    (sub : ∀ p ∈ B, α • (p.comp J) ∈ range g) (b : V) :
    ∃ h, Periods L h ∧ Templates h (range g) ∧ (∀ x, h x + h (b-x) = 1) ∧
       ∀ x, 1/3 ≤ h x := by
  obtain ⟨N,hn⟩ := exists_nat_gt (3*α)
  have pn : (0:ℝ) < N := by linarith
  let shift : W := (2:ℝ)⁻¹ • (a - (N:ℝ) • J b)
  let T (x : V) := (N:ℝ) • J x + shift
  let h (x : V) := 1/2 + (α/N)*(u (T x)-1/2)
  have l := laws m
  refine ⟨h,?_,?_,?_,?_⟩
  · intro x y hy
    have k : (N:ℝ) • J y ∈ K := by
      rw [Nat.cast_smul_eq_nsmul]; exact K.nsmul_mem (z y hy) N
    have e : T (x+y) = T x + (N:ℝ) • J y := by unfold T; rw [map_add,smul_add]; abel
    unfold h; rw [e,l.per _ _ k]
  · intro x
    have ct : Continuous T := (continuous_const.smul J.continuous_of_finiteDimensional).add continuous_const
    filter_upwards [(ct.tendsto x).eventually (tu (T x))] with y hy
    obtain ⟨p,hp,e⟩ := hy
    refine ⟨_,sub p hp,?_⟩
    have d : T y-T x = (N:ℝ) • J (y-x) := by
      unfold T; rw [map_sub,smul_sub,add_sub_add_right_eq_sub]
    unfold h
    rw [e,d,map_smul,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,smul_eq_mul]
    field_simp; ring
  · intro x
    have e : T (b-x) = a-T x := by
      unfold T shift
      rw [map_sub,smul_sub]
      module
    unfold h
    rw [e]
    linear_combination (α/N) * l.symm (T x)
  · intro x
    have r := mul_nonneg (div_pos pa pn).le (l.nn (T x))
    have v : α / N ≤ (1:ℝ)/3 := (div_le_iff₀ pn).mpr (by linarith)
    unfold h; linarith

theorem realization {r : ℝ} (sp : Sparse L) (pr : 0 < r)
    (rad : Inradius g r) (separation : ∀ z ∈ L, 1 ≤ r * ‖b-z‖)
    (ex : Exposed g)
    {a : W} {u : W → ℝ} {B : Set (W →ₗ[ℝ] ℝ)}
    (J : V →ₗ[ℝ] W) (z : ∀ v ∈ L, J v ∈ K)
    (m : MinimalValid K a u) (tu : Templates u B) (α : ℝ) (pa : 0 < α)
    (sub : ∀ p ∈ B, α • (p.comp J) ∈ range g) :
    ∃ π, MinimalValid L b π ∧ grads π = range g ∧ Pieces π g ∧ Genuine π ∧
      (Indecomposable g → Facet L b π ∧ Extreme L b π) := by
  obtain ⟨h,ph,th,sh,low⟩ := background J z m tu α pa sub b
  obtain ⟨d,env⟩ := distanceExists sp pr rad
  obtain ⟨td,nd,zero,supp⟩ := distanceProps sp pr rad env
  have hit : 1 ≤ d b := by
    obtain ⟨v,hv,le⟩ := env.1 b
    obtain ⟨i,hi⟩ := rad (b-v)
    exact (separation v hv).trans (hi.trans (le i))
  obtain ⟨valid,eq,tp⟩ := realizeClip env td nd zero hit supp ex ph th sh low
  have p := piecesOfTemplates tp eq.ge
  refine ⟨_,valid,eq,p,?_,fun ind => indecomposable_facet valid p ex ind⟩
  intro v hv
  obtain ⟨i,hi⟩ := rad v
  obtain ⟨x,hx⟩ := p.realized i
  obtain ⟨n,hn,e⟩ := ((eventually_gt_atTop (0:ℕ)).and ((small v).eventually hx)).exists
  rw [divN,hv,map_smul,smul_eq_mul] at e
  have l : g i v = 0 := (mul_eq_zero.mp (by linarith : (n:ℝ)⁻¹ * g i v = 0)).resolve_left (by positivity)
  apply norm_eq_zero.mp
  exact le_antisymm (nonpos_of_mul_nonpos_right (hi.trans l.le) pr) (norm_nonneg _)
end Slope
#print axioms Slope.realization
