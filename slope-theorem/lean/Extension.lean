import End
import Bounds
open Filter Topology Set
noncomputable section
namespace Slope
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {k : ℕ} {g : Forms V k}

-- A polytope is represented by a finite maximum of linear forms.
def PolySupport (f : V → ℝ) := ∃ n : ℕ, ∃ a : Forms V n,
  ∀ x, ∃ i, Wins a i x ∧ f x = a i x

-- In support coordinates Minkowski sum is addition, and translation is linear.
def Indecomposable (g : Forms V k) :=
  ∀ f h : V → ℝ, PolySupport f → PolySupport h →
    (∀ x i, Wins g i x → f x + h x = g i x) →
    ∃ (c : ℝ) (a : V →ₗ[ℝ] ℝ), 0 ≤ c ∧ ∀ x i, Wins g i x → f x = c * g i x + a x

theorem winner (g : Forms V k) (x : V) : ∃ i, Wins g i x := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => g i x)
    ⟨none,Finset.mem_univ _⟩
  exact ⟨i,fun j => hi j (Finset.mem_univ j)⟩

variable [FiniteDimensional ℝ V]

theorem indecompRigid (ex : Exposed g) (ind : Indecomposable g) : Rigid g := by
  intro q w
  obtain ⟨t,ht,wr⟩ := uniform g q fun x i j hi hj =>
    le_antisymm (w x j hj i) (w x i hi j)
  let Q : Forms V k := fun j => t • q j
  let R : Forms V k := fun j => g j - t • q j
  choose idx ix using winner g
  let f := fun x => Q (idx x) x
  let h := fun x => R (idx x) x
  have wq (x : V) (i) (hi : Wins g i x) : Wins Q i x := by
    intro j
    simp only [Q,LinearMap.smul_apply,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (w x i hi j) ht.le
  have fp : PolySupport f := ⟨k,Q,fun x => ⟨_,wq x _ (ix x),rfl⟩⟩
  have hp : PolySupport h := ⟨k,R,fun x => ⟨_,wr _ x (ix x),rfl⟩⟩
  have dec (x : V) (i) (hi : Wins g i x) : f x + h x = g i x := by
    have e := le_antisymm (hi (idx x)) (ix x i)
    simp only [f,h,Q,R,LinearMap.sub_apply]
    rw [add_sub_cancel,e]
  obtain ⟨c,a,_,eq⟩ := ind f h fp hp dec
  refine ⟨c/t,t⁻¹ • a,?_⟩
  intro i x
  have onCone (y : V) (hy : Wins g i y) : t * q i y = c * g i y + a y := by
    rw [← eq y i hy]
    exact le_antisymm (wq y _ (ix y) i) (wq y i hy _)
  obtain ⟨p,_,ne⟩ := anchor ex i (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  have shift : Tendsto (fun n => p + divN n x) atTop (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).add (small x)
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop (0:ℕ)).and (shift.eventually ne)).exists
  have e := onCone _ he.1
  simp only [map_add,divN,map_smul,smul_eq_mul] at e
  have rel : t * q i x = c * g i x + a x := by
    apply mul_left_cancel₀ (by positivity : (n:ℝ)⁻¹ ≠ 0)
    linarith [onCone p ne.self_of_nhds.1]
  simp only [LinearMap.smul_apply,smul_eq_mul]
  field_simp
  linarith

theorem indecomposable_facet {L : AddSubgroup V} {b : V} {π : V → ℝ}
    (m : MinimalValid L b π) (p : Pieces π g) (ex : Exposed g) (ind : Indecomposable g) :
    Facet L b π ∧ Extreme L b π := by
  have f := rigid_facet p ex (indecompRigid ex ind) m
  exact ⟨f,extreme_of_facet f⟩

#print axioms indecomposable_facet
end Slope
