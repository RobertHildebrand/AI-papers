import Equivariant.Reflection
import Equivariant.EdgeParameters

namespace Equivariant

/-- One occurrence of an edge trace, with its coefficient and orientation. -/
structure TraceTerm (ι : Type*) where
  edge : ι
  coefficient : ℝ
  reverse : Bool

abbrev TraceRow (ι : Type*) := List (TraceTerm ι)

def TraceRow.evaluate {ι : Type*} (row : TraceRow ι) (f : ℝ → ι → ℝ) (t : ℝ) : ℝ :=
  (row.map fun term => term.coefficient*f (edgeParameter term.reverse t) term.edge).sum

/-- The two constant linear forms obtained by separating t and 1-t. -/
def TraceRow.linearPart {ι : Type*} (row : TraceRow ι) (reverse : Bool) :
    (ι → ℝ) →ₗ[ℝ] ℝ :=
  (row.map fun term => if term.reverse=reverse then
    term.coefficient • LinearMap.proj term.edge else 0).sum

lemma trace_row_split {ι : Type*} (row : TraceRow ι) (f : ℝ → ι → ℝ) (t : ℝ) :
    row.evaluate f t=row.linearPart false (f t)+row.linearPart true (f (1-t)) := by
  induction row with
  | nil => simp [TraceRow.evaluate,TraceRow.linearPart]
  | cons term rest ih =>
    rcases term with ⟨i,c,r⟩
    cases r <;>
      simp [TraceRow.evaluate,TraceRow.linearPart,edgeParameter,
        List.map_cons,List.sum_cons] at ih ⊢ <;> linarith

/-- Stacking rows is simply a linear map to a product space. -/
def traceMatrix {ι ρ : Type*} (rows : ρ → TraceRow ι) (reverse : Bool) :
    (ι → ℝ) →ₗ[ℝ] (ρ → ℝ) := LinearMap.pi fun r => (rows r).linearPart reverse

lemma trace_system_iff {ι ρ : Type*} (rows : ρ → TraceRow ι)
    (f : ℝ → ι → ℝ) (t : ℝ) :
    (∀ r, (rows r).evaluate f t=0) ↔
      traceMatrix rows false (f t)+traceMatrix rows true (f (1-t))=0 := by
  constructor
  · intro h
    funext r
    exact (trace_row_split (rows r) f t).symm.trans (h r)
  · intro h r
    have he := congrFun h r
    exact (trace_row_split (rows r) f t).trans he

/-- Any nonzero solution of any finite collection of oriented trace rows
produces a continuous, refined piecewise-affine solution, zero at both
endpoints and detected at one of the two interior samples. This includes
zero rows, signed identifications, and three-edge equations uniformly. -/
theorem trace_system_witness {ι ρ : Type*} (rows : ρ → TraceRow ι)
    (f : ℝ → ι → ℝ)
    (hf : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ r, (rows r).evaluate f t=0)
    (hne : ∃ t ∈ Set.Icc (0:ℝ) 1, f t ≠ 0)
    (m : ℕ) (hm : 3 ≤ m) :
    ∃ g : ℝ → ι → ℝ, Continuous g ∧ GridAffine m g ∧ g 0=0 ∧ g 1=0 ∧
      (∀ t r, (rows r).evaluate g t=0) ∧
      (∃ i, g (1/(m:ℝ)) i ≠ 0 ∨ g (1-1/(m:ℝ)) i ≠ 0) := by
  classical
  obtain ⟨t,ht,hnt⟩ := hne
  have heq : ∀ s ∈ Set.Icc (0:ℝ) 1,
      traceMatrix rows false (f s)+traceMatrix rows true (f (1-s))=0 :=
    fun s hs => (trace_system_iff rows f s).mp (hf s hs)
  obtain ⟨g,hg,hga,hg0,hg1,hge,hgn⟩ := reflection_witness
    (traceMatrix rows false) (traceMatrix rows true) (f t) (f (1-t))
    (equation_kernelPair _ _ f heq t ht) (Or.inl hnt) m hm
  refine ⟨g,hg,hga,hg0,hg1,fun s => (trace_system_iff rows g s).mpr (hge s),?_⟩
  by_contra hn
  push_neg at hn
  have h0 : g (1/(m:ℝ))=0 := funext fun i => (hn i).1
  have h1 : g (1-1/(m:ℝ))=0 := funext fun i => (hn i).2
  exact hgn.elim (fun h => h h0) (fun h => h h1)

end Equivariant
