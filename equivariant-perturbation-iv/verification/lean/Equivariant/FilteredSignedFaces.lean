import Equivariant.SignedEdgeChart
import Equivariant.FilteredSignedTransport
import Equivariant.FaceKinds

namespace Equivariant

/-- Signed identifications are preserved on every face dimension. At
vertices this is the grid-zero condition; edges and triangles use the
checked transport lemmas. -/
theorem filtered_signed_face_transport (m q : ℕ) (hq : 0 < q) (s : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (I J : GridFace) (hkind : I.kind=J.kind)
    (g : SignedMove) (hg : OnGrid q g.shift)
    (hmap : Set.MapsTo g.apply (I.carrier q) (J.carrier q))
    (u v : Point → ℝ) (H : FilteredData m q s u v)
    (hzv : ∀ x, OnGrid q x → v x=0)
    (hcanon : ∀ i j b, HasCanonicalVertex (u ∘ trianglePoint q i j b))
    (he : ∀ x ∈ I.carrier q, u (g.apply x)=g.sign*u x) :
    ∀ x ∈ I.carrier q, v (g.apply x)=g.sign*v x := by
  cases I with
  | vertex i j =>
    intro x hx
    have hxG : OnGrid q x := ⟨i,j,Set.mem_singleton_iff.mp hx⟩
    rw [hzv _ (g.grid_apply hg hxG),hzv x hxG,mul_zero]
  | edge i j d =>
    cases J with
    | vertex k l => cases d <;> simp [GridFace.kind] at hkind
    | edge k l e => exact filtered_signed_edge_transport m q hq s hs g hg i j k l d e hmap u v H.edges he
    | triangle k l b => cases d <;> simp [GridFace.kind] at hkind
  | triangle i j b =>
    cases J with
    | vertex k l => simp [GridFace.kind] at hkind
    | edge k l e => cases e <;> simp [GridFace.kind] at hkind
    | triangle k l c => exact filtered_signed_transport m q hq s hs i j k l b c g hg hmap u v H he (hcanon i j b)

end Equivariant
