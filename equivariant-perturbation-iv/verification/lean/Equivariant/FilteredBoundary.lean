import Equivariant.TraceFilter
import Equivariant.CanonicalVertices

namespace Equivariant

inductive TriangleSide where
  | bottom | left | diagonal
  deriving DecidableEq

def boundaryTrace (side : TriangleSide) (u : Point → ℝ) : ℝ → ℝ :=
  match side with
  | .bottom => fun t => u (t,0)
  | .left => fun t => u (0,t)
  | .diagonal => fun t => u (1-t,t)

def FilteredBoundary (m : ℕ) (s : ℝ) (u v : Point → ℝ) : Prop :=
  ∀ side t, t ∈ Set.Icc (0:ℝ) 1 → boundaryTrace side v t=traceFilter m s (boundaryTrace side u) t

def mirrorSide : TriangleSide → TriangleSide × Bool
  | .bottom => (.bottom,true)
  | .left => (.diagonal,false)
  | .diagonal => (.left,false)

def swapSide : TriangleSide → TriangleSide × Bool
  | .bottom => (.left,false)
  | .left => (.bottom,false)
  | .diagonal => (.diagonal,true)

lemma boundaryTrace_mirror (side : TriangleSide) (u : Point → ℝ) :
    boundaryTrace side (u ∘ mirrorPoint)=boundaryTrace (mirrorSide side).1 u ∘ edgeParameter (mirrorSide side).2 := by
  cases side <;> funext t <;> simp [boundaryTrace,mirrorPoint,mirrorSide,edgeParameter]

lemma boundaryTrace_swap (side : TriangleSide) (u : Point → ℝ) :
    boundaryTrace side (u ∘ swapPoint)=boundaryTrace (swapSide side).1 u ∘ edgeParameter (swapSide side).2 := by
  cases side <;> funext t <;> simp [boundaryTrace,swapPoint,swapSide,edgeParameter]

lemma FilteredBoundary.comp (m : ℕ) (s : ℝ) (u v : Point → ℝ) (h : FilteredBoundary m s u v)
    (C : Point → Point) (P : TriangleSide → TriangleSide × Bool)
    (hC : ∀ side f, boundaryTrace side (f ∘ C)=boundaryTrace (P side).1 f ∘ edgeParameter (P side).2) :
    FilteredBoundary m s (u ∘ C) (v ∘ C) := by
  intro side t ht
  rw [hC side v,hC side u,traceFilter_orientation]
  exact h (P side).1 (edgeParameter (P side).2 t) (edgeParameter_mem _ ht)

lemma FilteredBoundary.mirror {m : ℕ} {s : ℝ} {u v : Point → ℝ} (h : FilteredBoundary m s u v) :
    FilteredBoundary m s (u ∘ mirrorPoint) (v ∘ mirrorPoint) :=
  h.comp m s u v mirrorPoint mirrorSide boundaryTrace_mirror

lemma FilteredBoundary.swap {m : ℕ} {s : ℝ} {u v : Point → ℝ} (h : FilteredBoundary m s u v) :
    FilteredBoundary m s (u ∘ swapPoint) (v ∘ swapPoint) :=
  h.comp m s u v swapPoint swapSide boundaryTrace_swap

lemma FilteredBoundary.zero_trace {m : ℕ} {s : ℝ} {u v : Point → ℝ}
    (h : FilteredBoundary m s u v) (hs : s ∈ Set.Icc (0:ℝ) 1) (side : TriangleSide)
    (hz : ∀ t ∈ Set.Icc (0:ℝ) 1, boundaryTrace side u t=0) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, boundaryTrace side v t=0 := by
  have he : traceFilter m s (boundaryTrace side u)=0 := by
    have h0 := traceFilter_congr m s hs (boundaryTrace side u) 0 hz
    simpa using h0
  intro t ht
  rw [h side t ht,he]
  rfl

lemma FilteredBoundary.vertex_zero {m : ℕ} {s : ℝ} {u v : Point → ℝ}
    (h : FilteredBoundary m s u v) (hm : 3 ≤ m) : v (0,0)=0 ∧ v (1,0)=0 ∧ v (0,1)=0 := by
  have hbot := traceFilter_regular m hm s (boundaryTrace .bottom u)
  have hleft := traceFilter_regular m hm s (boundaryTrace .left u)
  exact ⟨(h .bottom 0 (by norm_num)).trans hbot.2.2.1,
    (h .bottom 1 (by norm_num)).trans hbot.2.2.2,
    (h .left 1 (by norm_num)).trans hleft.2.2.2⟩

end Equivariant
