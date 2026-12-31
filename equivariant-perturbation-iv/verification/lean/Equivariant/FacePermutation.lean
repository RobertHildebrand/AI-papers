import Equivariant.FaceKinds
import Equivariant.EdgeGeometry

namespace Equivariant

def GridFace.negate : GridFace → GridFace
  | .vertex i j => .vertex (-i) (-j)
  | .edge i j .horizontal => .edge (-i-1) (-j) .horizontal
  | .edge i j .vertical => .edge (-i) (-j-1) .vertical
  | .edge i j .diagonal => .edge (-i-1) (-j+1) .diagonal
  | .triangle i j b => .triangle (-i) (-j) (!b)

lemma GridFace.negate_involution (I : GridFace) : I.negate.negate=I := by
  cases I with
  | vertex i j => simp [GridFace.negate]
  | edge i j d => cases d <;> simp [GridFace.negate]
  | triangle i j b => simp [GridFace.negate]

lemma GridFace.negate_kind (I : GridFace) : I.negate.kind=I.kind := by
  cases I with
  | edge i j d => cases d <;> rfl
  | vertex i j => rfl
  | triangle i j b => rfl

lemma GridFace.negate_mem (q : ℕ) (I : GridFace) (x : Point)
    (hx : x ∈ I.carrier q) : -x ∈ I.negate.carrier q := by
  cases I with
  | vertex i j =>
    rcases hx with rfl
    simp [GridFace.negate,GridFace.carrier,neg_div]
  | edge i j d =>
    obtain ⟨t,ht,rfl⟩ := hx
    cases d <;> refine ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_⟩
    all_goals ext <;> simp [GridFace.negate,edgeVector] <;> ring
  | triangle i j b =>
    obtain ⟨v,hv,rfl⟩ := hx
    refine ⟨v,hv,?_⟩
    cases b <;> ext <;> simp [GridFace.negate] <;> ring

lemma GridFace.negate_mem_iff (q : ℕ) (I : GridFace) (x : Point) :
    x ∈ I.negate.carrier q ↔ -x ∈ I.carrier q := by
  constructor
  · intro hx
    simpa only [GridFace.negate_involution] using I.negate.negate_mem q x hx
  · intro hx
    simpa only [neg_neg] using I.negate_mem q (-x) hx

/-- Cyclically move the sum argument to an input by negating it:
x+y=z becomes y+(-z)=-x. This keeps every face on the same mesh. -/
def FaceTriple.rotate (r : FaceTriple) : FaceTriple :=
  ⟨r.second,r.third.negate,r.first.negate⟩

theorem FaceTriple.Valid.rotate (q : ℕ) (r : FaceTriple) (hv : r.Valid q) :
    r.rotate.Valid q := by
  refine ⟨?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := hv.2.1 y hy
    refine ⟨-(x+y),r.third.negate_mem q (x+y) hxy,?_⟩
    have he : y+(-(x+y))=-x := by abel
    change y+(-(x+y)) ∈ r.first.negate.carrier q
    rw [he]
    exact r.first.negate_mem q x hx
  · intro z hz
    have hz' := (r.third.negate_mem_iff q z).mp hz
    obtain ⟨x,hx,y,hy,he⟩ := hv.2.2 (-z) hz'
    have he' : z=-(x+y) := by rw [he,neg_neg]
    refine ⟨y,hy,?_⟩
    change y+z ∈ r.first.negate.carrier q
    rw [he',show y+(-(x+y))=-x by abel]
    exact r.first.negate_mem q x hx
  · intro w hw
    have hw' := (r.first.negate_mem_iff q w).mp hw
    obtain ⟨y,hy,he⟩ := hv.1 (-w) hw'
    refine ⟨y,hy,-(-w+y),r.third.negate_mem q (-w+y) he,?_⟩
    abel

/-- Exact functional transfer under the same signed permutation. Using
three profiles avoids imposing an unjustified global oddness assumption. -/
theorem face_equation_rotate_iff (q : ℕ) (I J K : GridFace) (a b c : Point → ℝ) :
    (∀ x ∈ I.carrier q, ∀ y ∈ J.carrier q, x+y ∈ K.carrier q → a x+b y=c (x+y)) ↔
    (∀ y ∈ J.carrier q, ∀ z ∈ K.negate.carrier q,
      y+z ∈ I.negate.carrier q → b y+(-c (-z))= -a (-(y+z))) := by
  constructor
  · intro he y hy z hz hyz
    have hx := (I.negate_mem_iff q (y+z)).mp hyz
    have hsum : -(y+z)+y=-z := by abel
    have h := he (-(y+z)) hx y hy (by rw [hsum]; exact (K.negate_mem_iff q z).mp hz)
    rw [hsum] at h
    linarith
  · intro he x hx y hy hxy
    have hsum : y+(-(x+y))=-x := by abel
    have h := he y hy (-(x+y)) (K.negate_mem q (x+y) hxy)
      (by rw [hsum]; exact I.negate_mem q x hx)
    rw [hsum,neg_neg,neg_neg] at h
    linarith

end Equivariant
