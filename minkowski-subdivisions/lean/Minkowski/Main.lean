import Minkowski.Transport
import Mathlib.Order.Interval.Set.Infinite
namespace Minkowski
variable {ι : Type*} [Fintype ι] {P : Set (Set (Vec ι))}

def SpanningEdges (P : Set (Set (Vec ι))) :=
  Submodule.span ℝ {d | EdgeVector P d} = ⊤

def LinearProduct (P : Set (Set (Vec ι))) :=
  ∃ (e : Vec ι ≃ₗ[ℝ] Vec ι) (E : Set (Pair ι)), Matching E ∧ changeCoords e P = ProductGrid E

omit [Fintype ι] in theorem LinearProduct.group (h : LinearProduct P) : GroupProperty P := by
  obtain ⟨e,E,m,eq⟩ := h
  have g := change_group e.symm m.group
  rwa [← eq,undo] at g

theorem normalize_edges [DecidableEq ι] (s : SpanningEdges P) :
    ∃ e : Vec ι ≃ₗ[ℝ] Vec ι, UnitEdges (changeCoords e P) := by
  obtain ⟨B,sub,span,ind⟩ := exists_linearIndependent ℝ {d | EdgeVector P d}
  have full : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : B → Vec ι)) := by
    rw [Subtype.range_val,span,show Submodule.span ℝ {d | EdgeVector P d} = ⊤ from s]
  let b := Module.Basis.mk ind full
  let f := b.indexEquiv (Pi.basisFun ℝ ι)
  let c := b.reindex f
  refine ⟨c.equivFun,fun i => ?_⟩
  have ed : EdgeVector P (c i) := by
    unfold c b
    rw [Module.Basis.reindex_apply,Module.Basis.mk_apply]
    exact sub (f.symm i).property
  have eq : c.equivFun (c i) = spike i 1 := by
    funext j
    rw [Module.Basis.equivFun_self]
    simp [spike,eq_comm]
  rw [← eq]
  exact change_edge _ ed

namespace ComplexData
variable (D : ComplexData P)
include D
theorem low_add (A : FacetPresentation P) (S : SumFacets P) (dim : 0 < Fintype.card ι) :
    LowTest P ↔ AddClosed P := by
  obtain ⟨C,hC,_⟩ := D.cover 0
  obtain ⟨v,_,hv⟩ := D.hasVertex C hC
  refine ⟨fun t => ?_,fun a I hi J hj _ _ => a I hi J hj⟩
  have w := low_weak t dim
  exact weak_group_add (vertex_group w.points D.finiteVertices D.generates ⟨v,hv⟩)
    w (D.geometry A) S

theorem linear_classification [LinearOrder ι] (A : FacetPresentation P) (s : SpanningEdges P) :
    AddClosed P ↔ LinearProduct P := by
  refine ⟨fun a => ?_,fun p => p.group.2.2⟩
  obtain ⟨e,u⟩ := normalize_edges s
  obtain ⟨E,m,eq⟩ := (classification ((change_data e D).frame u) (change_geometry e D A)).mp
    (change_add e a)
  exact ⟨e,E,m,eq⟩

theorem edge_span (S : SumFacets P) (dim : 1 < Fintype.card ι) : SpanningEdges P := by
  classical
  let L := Submodule.span ℝ {d | EdgeVector P d}
  obtain ⟨C,hC,_⟩ := D.cover 0
  obtain ⟨v,_,hv⟩ := D.hasVertex C hC
  have cut (x : Vec ι) (ne : x ≠ 0) : ∃ a, lin a x ≠ 0 ∧ ∀ y ∈ Wall a, y ∈ L := by
    obtain ⟨a,u,w,_,_,le,gt,s,ed,eq⟩ := S {v} hv {v} hv (x+(v+v)) (by
      rw [Set.singleton_add_singleton]; simpa using ne)
    have b := le (v+v) ⟨v,rfl,v,rfl,rfl⟩
    rw [lin_add a x] at gt
    refine ⟨a,by linarith,fun y hy => ?_⟩
    rw [← eq] at hy
    exact Submodule.span_mono (show (s : Set (Vec ι)) ⊆ {d | EdgeVector P d} from fun d h => ed d h) hy
  by_contra bad
  obtain ⟨z,hz⟩ : ∃ z, z ∉ L := by
    by_contra! h
    exact bad (top_unique fun x _ => h x)
  have inc (x : Vec ι) (hx : x ∈ L) : x = 0 := by
    by_contra ne
    obtain ⟨a,n,k⟩ := cut x ne
    have p := k (z - (lin a z / lin a x) • x) (by
      change lin a _ = 0
      rw [lin_sub,lin_scale,div_mul_cancel₀ _ n,sub_self])
    exact hz (by simpa using L.add_mem p (L.smul_mem (lin a z / lin a x) hx))
  obtain ⟨i,j,ij⟩ := Fintype.one_lt_card_iff.mp dim
  obtain ⟨a,n,k⟩ := cut (spike i 1) (by intro e; simpa [spike] using congrFun e i)
  let t := lin a (spike j 1) / lin a (spike i 1)
  have e := inc _ (k (spike j 1 - t • spike i 1) (by
    change lin a _ = 0
    unfold t
    rw [lin_sub,lin_scale,div_mul_cancel₀ _ n,sub_self]))
  simpa [spike,Ne.symm ij] using congrFun e j
end ComplexData
end Minkowski

namespace Minkowski
namespace ComplexData
variable {ι : Type*} [Fintype ι] {P : Set (Set (Vec ι))} (D : ComplexData P)
include D

theorem line_span (dim : Fintype.card ι = 1) : SpanningEdges P := by
  classical
  obtain ⟨i,all⟩ := Fintype.card_eq_one_iff.mp dim
  have exti {x y : Vec ι} (h : x i = y i) : x = y := by
    funext j; rwa [all j]
  let f := fun x : Vec ι => x i
  obtain ⟨r,hr,miss⟩ := (Set.Icc_infinite (show (0:ℝ) < 1 by norm_num)).exists_notMem_finite
    ((D.finiteVertices (fun _ => 1)).image f)
  let x : Vec ι := fun _ => r
  have nv : x ∉ vertices P := fun h => miss ⟨x,⟨h,fun _ => by
    change |r| ≤ 1; rw [abs_of_nonneg hr.1]; exact hr.2⟩,rfl⟩
  obtain ⟨C,hC,p⟩ := D.cover x
  obtain ⟨B,b⟩ := D.bounded _ hC
  have fin : (C ∩ vertices P).Finite := (D.finiteVertices B).subset (fun _ h => ⟨h.2,b _ h.1⟩)
  have ne := (D.hasVertex _ hC).image f
  obtain ⟨_,⟨u,hu,rfl⟩,lo⟩ := (fin.image f).exists_minimal ne
  obtain ⟨_,⟨v,hv,rfl⟩,hi⟩ := (fin.image f).exists_maximal ne
  have bounds (y : Vec ι) (h : Hull (C ∩ vertices P) y) : u i ≤ y i ∧ y i ≤ v i := by
    induction h with
    | @base z hz =>
      have m := Set.mem_image_of_mem f hz
      exact ⟨le_of_not_gt (fun l => l.not_ge (lo m l.le)),le_of_not_gt (fun l => l.not_ge (hi m l.le))⟩
    | @combine a c t _ _ l g s w =>
      simp only [mix,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      constructor <;> nlinarith [s.1,s.2,w.1,w.2]
  have lt : u i < v i := by
    obtain ⟨a,c⟩ := bounds x (D.hull _ hC _ p)
    exact lt_of_le_of_ne (a.trans c) (fun e => nv ((exti (a.antisymm (c.trans e.ge))) ▸ hu.2))
  have edge : EdgeVector P (v-u) := by
    refine ⟨u,hu.2,by simpa using hv.2,?_⟩
    suffices C = {z | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u + t • (v-u) = z} by rwa [← this]
    ext z
    constructor
    · intro hz
      obtain ⟨a,c⟩ := bounds z (D.hull _ hC _ hz)
      refine ⟨(z i-u i)/(v i-u i),div_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr lt.le),
        (div_le_one (sub_pos.mpr lt)).mpr (by linarith),exti ?_⟩
      simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr lt.ne')]
      ring
    · rintro ⟨t,l,g,rfl⟩
      exact D.convex _ hC _ hu.1 _ hv.1 t l g
  apply top_unique
  intro z _
  have eq : (z i/(v i-u i)) • (v-u) = z := by
    apply exti
    simp [div_mul_cancel₀ _ (sub_ne_zero.mpr lt.ne')]
  rw [← eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span edge)

theorem equivalences [LinearOrder ι] (A : FacetPresentation P) (S : SumFacets P)
    (dim : 0 < Fintype.card ι) :
    (GroupProperty P ↔ AddClosed P) ∧ (AddClosed P ↔ LowTest P) ∧
    (LowTest P ↔ LinearProduct P) ∧ (GroupProperty P ↔ SingleProjections P) := by
  have s : SpanningEdges P := by
    rcases eq_or_lt_of_le (show 1 ≤ Fintype.card ι from dim) with h|h
    · exact D.line_span h.symm
    · exact D.edge_span S h
  have c := D.linear_classification A s
  have g : GroupProperty P ↔ AddClosed P := ⟨fun h => h.2.2,fun h => (c.mp h).group⟩
  have l := D.low_add A S dim
  exact ⟨g,l.symm,l.trans c,all_projections D.meets (D.geometry A) D.finiteFaces,
    fun h => g.mpr ((projection_test D.cover D.meets).mpr (single_implies_third h))⟩
end ComplexData
end Minkowski
