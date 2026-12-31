import Equivariant.PeriodicQuotient
import Equivariant.GroupFacetCriterion

namespace Equivariant

def gridSubgroup (q : ℕ) : AddSubgroup Point where
  carrier := OnGrid q
  zero_mem' := ⟨0,0,by ext <;> simp⟩
  add_mem' := OnGrid.add
  neg_mem' := OnGrid.neg

/-- The actual finite group (1/q Z²)/Z² inside the plane torus. -/
def gridTorus (q : ℕ) : AddSubgroup PlaneTorus := (gridSubgroup q).map torusProjection

lemma gridTorus_mem_iff (q : ℕ) (t : PlaneTorus) :
    t ∈ gridTorus q ↔ ∃ x, OnGrid q x ∧ torusProjection x=t := Iff.rfl

lemma integer_division_representative (q : ℕ) (hq : 0 < q) (i : ℤ) :
    ∃ a : Fin q, (i:ℝ)/q-(a:ℝ)/q=((i/(q:ℤ):ℤ):ℝ) := by
  have hqz : (0:ℤ)<q := by exact_mod_cast hq
  have hr0 := Int.emod_nonneg i (ne_of_gt hqz)
  have hrq := Int.emod_lt_of_pos i hqz
  let a : Fin q := ⟨(i%(q:ℤ)).toNat,by omega⟩
  refine ⟨a,?_⟩
  have ha : (a:ℝ)=((i%(q:ℤ):ℤ):ℝ) := by
    change (((i%(q:ℤ)).toNat:ℕ):ℝ)=_
    exact_mod_cast (Int.toNat_of_nonneg hr0)
  have he := Int.mul_ediv_add_emod i (q:ℤ)
  have he' : (q:ℝ)*((i/(q:ℤ):ℤ):ℝ)+((i%(q:ℤ):ℤ):ℝ)=(i:ℝ) := by exact_mod_cast he
  have hqr : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  rw [ha,←sub_div,div_eq_iff hqr]
  nlinarith

noncomputable def finiteGridPoint (q : ℕ) (a : Fin q × Fin q) : Point := ((a.1:ℝ)/q,(a.2:ℝ)/q)

lemma finiteGridPoint_onGrid (q : ℕ) (a : Fin q × Fin q) : OnGrid q (finiteGridPoint q a) :=
  ⟨a.1.val,a.2.val,by simp [finiteGridPoint]⟩

lemma grid_torus_representatives (q : ℕ) (hq : 0 < q) (t : PlaneTorus)
    (ht : t ∈ gridTorus q) :
    ∃ a : Fin q × Fin q, torusProjection (finiteGridPoint q a)=t := by
  obtain ⟨x,⟨i,j,rfl⟩,rfl⟩ := ht
  obtain ⟨a,ha⟩ := integer_division_representative q hq i
  obtain ⟨b,hb⟩ := integer_division_representative q hq j
  refine ⟨(a,b),?_⟩
  apply Eq.symm
  apply (torusProjection_eq_iff _ _).mpr
  refine ⟨i/(q:ℤ),j/(q:ℤ),?_⟩
  ext <;> simp only [Prod.fst_sub,Prod.snd_sub,finiteGridPoint,Nat.cast_one,div_one]
  · exact ha
  · exact hb

noncomputable def finiteGridClass (q : ℕ) (a : Fin q × Fin q) : gridTorus q :=
  ⟨torusProjection (finiteGridPoint q a),finiteGridPoint q a,finiteGridPoint_onGrid q a,rfl⟩

lemma finiteGridClass_surjective (q : ℕ) (hq : 0 < q) : Function.Surjective (finiteGridClass q) := by
  intro t
  obtain ⟨a,ha⟩ := grid_torus_representatives q hq t t.property
  exact ⟨a,Subtype.ext ha⟩

/-- Finiteness is proved using q² explicit representatives, rather than
postulated for the quotient group. -/
theorem gridTorus_finite (q : ℕ) (hq : 0 < q) : Finite (gridTorus q) :=
  Finite.of_surjective (finiteGridClass q) (finiteGridClass_surjective q hq)

/-- The checked finite-group kernel criterion on the paper's actual grid
quotient. There is no external minimality or polyhedral theorem premise. -/
theorem grid_extreme_iff_kernel (q : ℕ) (hq : 0 < q) (f : gridTorus q)
    (π : gridTorus q → ℝ) (hπ : MinimalProfile f π) :
    MidpointExtreme (GroupValid f) π ↔
      ∀ w : gridTorus q → ℝ, w 0=0 → w f=0 →
        (∀ x y, π x+π y=π (x+y) → w x+w y=w (x+y)) → w=0 := by
  letI := gridTorus_finite q hq
  letI := Fintype.ofFinite (gridTorus q)
  exact finite_group_extreme_iff_kernel f π hπ

end Equivariant
