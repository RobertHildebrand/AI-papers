import Equivariant.FaceDirections
import Equivariant.VertexRelations

namespace Equivariant

inductive FaceKind where
  | vertex | horizontal | vertical | diagonal | triangle
  deriving DecidableEq

def GridFace.kind : GridFace → FaceKind
  | .vertex _ _ => .vertex
  | .edge _ _ .horizontal => .horizontal
  | .edge _ _ .vertical => .vertical
  | .edge _ _ .diagonal => .diagonal
  | .triangle _ _ _ => .triangle

def FaceKind.profile : FaceKind → EdgeDirection → Bool
  | .vertex, _ => true
  | .horizontal, .horizontal => true
  | .vertical, .vertical => true
  | .diagonal, .diagonal => true
  | _, _ => false

lemma kind_profile_injective (a b : FaceKind)
    (h : ∀ d, a.profile d=b.profile d) : a=b := by
  have hH := h .horizontal
  have hV := h .vertical
  have hD := h .diagonal
  cases a <;> cases b <;> simp_all [FaceKind.profile]

lemma normal_constant_iff_profile (q : ℕ) (hq : 0 < q) (I : GridFace) (d : EdgeDirection) :
    ConstantOn (edgeNormal d) (I.carrier q) ↔ I.kind.profile d=true := by
  cases I with
  | vertex i j =>
      simpa only [GridFace.kind,FaceKind.profile,iff_true,eq_self] using
        (normal_constant_vertex q i j d)
  | edge i j a =>
      rw [normal_constant_edge_iff q hq i j d a]
      cases a <;> cases d <;> simp [GridFace.kind,FaceKind.profile] <;> decide
  | triangle i j b =>
      simpa only [GridFace.kind,FaceKind.profile,Bool.false_eq_true,iff_false,GridFace.carrier] using
        (normal_not_constant_triangle q hq i j b d)

lemma linear_constant_signed_image (g : SignedMove) (n : Point →ₗ[ℝ] ℝ)
    (I : Set Point) (h : ConstantOn n I) : ConstantOn n (g.apply '' I) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨g.sign*c+n g.shift,?_⟩
  rintro y ⟨x,hx,rfl⟩
  simp only [SignedMove.apply,map_add,map_smul,hc x hx,smul_eq_mul]

lemma signed_image_constant_iff (g : SignedMove) (n : Point →ₗ[ℝ] ℝ)
    (I J : Set Point) (hmap : g.apply '' I=J) : ConstantOn n I ↔ ConstantOn n J := by
  constructor
  · intro h
    rw [←hmap]
    exact linear_constant_signed_image g n I h
  · intro h
    have he := linear_constant_signed_image g.inverse n J h
    rwa [g.inverse_image_eq hmap] at he

/-- Translations and central reflections preserve face type and edge direction. -/
theorem signed_image_kind (q : ℕ) (hq : 0 < q) (I J : GridFace) (g : SignedMove)
    (hmap : g.apply '' I.carrier q=J.carrier q) : I.kind=J.kind := by
  apply kind_profile_injective
  intro d
  have he := (normal_constant_iff_profile q hq I d).symm.trans
    ((signed_image_constant_iff g (edgeNormal d) (I.carrier q) (J.carrier q) hmap).trans
      (normal_constant_iff_profile q hq J d))
  cases hI : I.kind.profile d <;> cases hJ : J.kind.profile d <;> simp_all

lemma kind_vertex_iff (I : GridFace) : I.kind= .vertex ↔ ∃ i j, I=GridFace.vertex i j := by
  cases I with
  | vertex i j => simp [GridFace.kind]
  | edge i j d => cases d <;> simp [GridFace.kind]
  | triangle i j b => simp [GridFace.kind]

lemma valid_vertex_first_kind (q : ℕ) (hq : 0 < q) (i j : ℤ) (J K : GridFace)
    (hv : (FaceTriple.mk (.vertex i j) J K).Valid q) : J.kind=K.kind := by
  let p : Point := ((i:ℝ)/q,(j:ℝ)/q)
  have he := vertex_first_image p (J.carrier q) (K.carrier q) hv.2.1 hv.2.2
  let g : SignedMove := ⟨1,p,Or.inl rfl⟩
  apply signed_image_kind q hq J K g
  change (fun x : Point => 1 • x+p) '' J.carrier q=K.carrier q
  simpa only [one_smul,add_comm] using he

lemma valid_vertex_sum_kind (q : ℕ) (hq : 0 < q) (i j : ℤ) (I J : GridFace)
    (hv : (FaceTriple.mk I J (.vertex i j)).Valid q) : I.kind=J.kind := by
  let p : Point := ((i:ℝ)/q,(j:ℝ)/q)
  have he := vertex_sum_image p (I.carrier q) (J.carrier q) hv.1 hv.2.1
  let g : SignedMove := ⟨-1,p,Or.inr rfl⟩
  apply signed_image_kind q hq I J g
  change (fun x : Point => (-1:ℝ) • x+p) '' I.carrier q=J.carrier q
  simpa only [neg_one_smul,sub_eq_add_neg,add_comm] using he

lemma FaceTriple.Valid.swap (q : ℕ) (I J K : GridFace)
    (hv : (FaceTriple.mk I J K).Valid q) : (FaceTriple.mk J I K).Valid q := by
  constructor
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := hv.2.1 y hy
    exact ⟨x,hx,by simpa only [add_comm] using hxy⟩
  constructor
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := hv.1 x hx
    exact ⟨y,hy,by simpa only [add_comm] using hxy⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,hxy⟩ := hv.2.2 z hz
    exact ⟨y,hy,x,hx,by simpa only [add_comm] using hxy⟩

end Equivariant
