import Equivariant.FaceDirections
import Equivariant.EdgeParameters

namespace Equivariant

lemma normal_zero_iff_parallel (d : EdgeDirection) (x : Point) :
    edgeNormal d x=0 ↔ x ∈ Submodule.span ℝ ({edgeVector d} : Set Point) := by
  constructor
  · intro hx
    apply Submodule.mem_span_singleton.mpr
    cases d
    · refine ⟨x.1,?_⟩
      ext <;> simp_all [edgeNormal,edgeVector]
    · refine ⟨x.2,?_⟩
      ext <;> simp_all [edgeNormal,edgeVector]
    · refine ⟨x.1,?_⟩
      change x.1+x.2=0 at hx
      ext <;> simp [edgeVector] <;> linarith
  · intro hx
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul,(normal_on_edge d d).mpr rfl,smul_zero]

lemma normal_eq_iff_parallel (d : EdgeDirection) (x y : Point) :
    edgeNormal d x=edgeNormal d y ↔ x-y ∈ Submodule.span ℝ ({edgeVector d} : Set Point) := by
  rw [←normal_zero_iff_parallel,map_sub,sub_eq_zero]

def orientationSign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def trianglePoint (q : ℕ) (i j : ℤ) (b : Bool) (x : Point) : Point :=
  (((i:ℝ)+orientationSign b*x.1)/q,((j:ℝ)+orientationSign b*x.2)/q)

def unitTransverse (d : EdgeDirection) (t : ℝ) : Point :=
  match d with
  | .horizontal => (0,t)
  | .vertical => (t,0)
  | .diagonal => (t,0)

noncomputable def triangleTransverse (q : ℕ) (i j : ℤ) (b : Bool) (d : EdgeDirection) (t : ℝ) : Point :=
  trianglePoint q i j b (unitTransverse d t)

lemma unit_normal_range (d : EdgeDirection) (x : Point) (hx : x ∈ standardTriangle) :
    edgeNormal d x ∈ Set.Icc (0:ℝ) 1 := by
  cases d <;> constructor <;> dsimp [edgeNormal] <;> linarith [hx.1,hx.2.1,hx.2.2]

lemma unitTransverse_mem (d : EdgeDirection) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    unitTransverse d t ∈ standardTriangle := by
  cases d <;> simpa [unitTransverse,standardTriangle] using ht

lemma unitTransverse_normal (d : EdgeDirection) (t : ℝ) : edgeNormal d (unitTransverse d t)=t := by
  cases d <;> simp [edgeNormal,unitTransverse]

lemma trianglePoint_mem (q : ℕ) (i j : ℤ) (b : Bool) (x : Point) (hx : x ∈ standardTriangle) :
    trianglePoint q i j b x ∈ triangle q i j b := ⟨x,hx,rfl⟩

lemma trianglePoint_normal (q : ℕ) (i j : ℤ) (b : Bool) (d : EdgeDirection) (x : Point) :
    edgeNormal d (trianglePoint q i j b x)=
      (edgeNormal d ((i:ℝ),(j:ℝ))+orientationSign b*edgeNormal d x)/q := by
  cases d <;> simp [edgeNormal,trianglePoint] <;> ring

lemma triangleTransverse_mem (q : ℕ) (i j : ℤ) (b : Bool) (d : EdgeDirection)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : triangleTransverse q i j b d t ∈ triangle q i j b :=
  trianglePoint_mem q i j b _ (unitTransverse_mem d t ht)

lemma triangleTransverse_normal (q : ℕ) (i j : ℤ) (b : Bool) (d : EdgeDirection) (t : ℝ) :
    edgeNormal d (triangleTransverse q i j b d t)=
      (edgeNormal d ((i:ℝ),(j:ℝ))+orientationSign b*t)/q := by
  rw [triangleTransverse,trianglePoint_normal,unitTransverse_normal]

/-- Every normal coordinate on the triangle is attained on a single
boundary edge, with parameter in [0,1]. -/
theorem triangle_transverse_covers (q : ℕ) (i j : ℤ) (b : Bool) (d : EdgeDirection)
    (x : Point) (hx : x ∈ triangle q i j b) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, edgeNormal d x=edgeNormal d (triangleTransverse q i j b d t) := by
  obtain ⟨v,hv,rfl⟩ := hx
  refine ⟨edgeNormal d v,unit_normal_range d v hv,?_⟩
  change edgeNormal d (trianglePoint q i j b v)=_
  rw [trianglePoint_normal,triangleTransverse_normal]

lemma oriented_interval_parameter (a b : ℝ) (s t : Bool)
    (hv : ∀ x ∈ Set.Icc (0:ℝ) 1, ∃ y ∈ Set.Icc (0:ℝ) 1,
      a+orientationSign s*x=b+orientationSign t*y) :
    ∃ reverse : Bool, ∀ x y : ℝ,
      a+orientationSign s*x=b+orientationSign t*y ↔ y=edgeParameter reverse x := by
  let A := orientationSign t*orientationSign s
  let B := orientationSign t*(a-b)
  have hA : A=1 ∨ A= -1 := by cases s <;> cases t <;> norm_num [A,orientationSign]
  have heq : ∀ x y : ℝ, a+orientationSign s*x=b+orientationSign t*y ↔ y=A*x+B := by
    intro x y
    cases s <;> cases t <;> dsimp [A,B,orientationSign] <;> constructor <;> intro h <;> linarith
  have hmap : ∀ x ∈ Set.Icc (0:ℝ) 1, A*x+B ∈ Set.Icc (0:ℝ) 1 := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hv x hx
    rwa [←(heq x y).mp he]
  obtain ⟨r,hr⟩ := signed_unit_parameter A B hA hmap
  exact ⟨r,fun x y => by rw [heq,hr]⟩

end Equivariant
