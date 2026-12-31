import Equivariant.GlobalFilteredEdges
import Equivariant.CanonicalScaling

namespace Equivariant

/-- Precisely the local properties used to verify the original face
relations. Global continuity and periodicity are proved separately. -/
structure FilteredData (m q : ℕ) (s : ℝ) (u v : Point → ℝ) : Prop where
  boundary : ∀ i j b, FilteredBoundary m s (u ∘ trianglePoint q i j b) (v ∘ trianglePoint q i j b)
  canonical : ∀ i j b, PreservesCanonical (u ∘ trianglePoint q i j b) (v ∘ trianglePoint q i j b)

lemma FilteredData.edges {m q : ℕ} {s : ℝ} {u v : Point → ℝ} (h : FilteredData m q s u v) :
    GlobalFilteredEdges m q s u v :=
  global_filtered_edges_of_boundary m q s u v (fun n => h.boundary n.1.1 n.1.2 n.2)

lemma trianglePoint_negate (q : ℕ) (i j : ℤ) (b : Bool) (x : Point) :
    -trianglePoint q i j b x=trianglePoint q (-i) (-j) (!b) x := by
  cases b <;> ext <;> simp [trianglePoint,orientationSign] <;> ring

/-- Signed argument permutations require the profile -u(-x), not oddness
of u. All reconstruction conditions survive that profile transformation. -/
lemma FilteredData.negative_reflection {m q : ℕ} {s : ℝ} {u v : Point → ℝ}
    (h : FilteredData m q s u v) :
    FilteredData m q s (fun x => -u (-x)) (fun x => -v (-x)) := by
  constructor
  · intro i j b
    have he := (h.boundary (-i) (-j) (!b)).mul (-1)
    simpa only [Function.comp_def,neg_one_mul,←trianglePoint_negate] using he
  · intro i j b
    have he := (h.canonical (-i) (-j) (!b)).mul (-1) (by norm_num)
    simpa only [Function.comp_def,neg_one_mul,←trianglePoint_negate] using he

end Equivariant
