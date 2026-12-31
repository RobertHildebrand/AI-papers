import Equivariant.FilteredCanonical

namespace Equivariant

/-- Filtering the boundary traces preserves a two-variable additive
representation once all canonical formulas are retained. -/
theorem filtered_functional_equation (m : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (U V : Point → ℝ) (a b A B : ℝ → ℝ) (ha0 : a 0=0) (hb0 : b 0=0)
    (hU : ∀ x y, (x,y) ∈ standardTriangle → U (x,y)=a x+b y)
    (hFB : FilteredBoundary m s U V) (hP : PreservesCanonical U V)
    (hA : ∀ t ∈ Set.Icc (0:ℝ) 1, A t=traceFilter m s a t)
    (hB : ∀ t ∈ Set.Icc (0:ℝ) 1, B t=traceFilter m s b t) :
    ∀ x y, (x,y) ∈ standardTriangle → V (x,y)=A x+B y := by
  have hbU : Set.EqOn (boundaryTrace .bottom U) a (Set.Icc 0 1) := by
    intro t ht
    change U (t,0)=a t
    rw [hU t 0 ⟨ht.1,le_rfl,by simpa using ht.2⟩,hb0,add_zero]
  have hlU : Set.EqOn (boundaryTrace .left U) b (Set.Icc 0 1) := by
    intro t ht
    change U (0,t)=b t
    rw [hU 0 t ⟨le_rfl,ht.1,by simpa using ht.2⟩,ha0,zero_add]
  have hc : CanonicalAtOrigin U := by
    intro x y hxy
    rw [hU x y hxy]
    exact (congrArg₂ (· + ·) (hbU ⟨hxy.1,by linarith [hxy.2.1,hxy.2.2]⟩)
      (hlU ⟨hxy.2.1,by linarith [hxy.1,hxy.2.2]⟩)).symm
  have hcV := hP.1 hc
  have hbottom : ∀ t ∈ Set.Icc (0:ℝ) 1, V (t,0)=A t := by
    intro t ht
    have he := hFB .bottom t ht
    rw [traceFilter_congr m s hs _ _ hbU,←hA t ht] at he
    exact he
  have hleft : ∀ t ∈ Set.Icc (0:ℝ) 1, V (0,t)=B t := by
    intro t ht
    have he := hFB .left t ht
    rw [traceFilter_congr m s hs _ _ hlU,←hB t ht] at he
    exact he
  intro x y hxy
  rw [hcV x y hxy,hbottom x ⟨hxy.1,by linarith [hxy.2.1,hxy.2.2]⟩,
    hleft y ⟨hxy.2.1,by linarith [hxy.1,hxy.2.2]⟩]

end Equivariant
