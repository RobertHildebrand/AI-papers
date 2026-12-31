import Equivariant.FaceKinds

namespace Equivariant

def edgeKind : EdgeDirection → FaceKind
  | .horizontal => .horizontal
  | .vertical => .vertical
  | .diagonal => .diagonal

lemma profile_true_iff (k : FaceKind) (d : EdgeDirection) :
    k.profile d=true ↔ k= .vertex ∨ k=edgeKind d := by
  cases k <;> cases d <;> simp [FaceKind.profile,edgeKind]

lemma normal_constant_iff_kind (q : ℕ) (hq : 0 < q) (I : GridFace) (d : EdgeDirection) :
    ConstantOn (edgeNormal d) (I.carrier q) ↔ I.kind= .vertex ∨ I.kind=edgeKind d :=
  (normal_constant_iff_profile q hq I d).trans (profile_true_iff I.kind d)

lemma constant_normal_difference (g : Point →ₗ[ℝ] ℝ) (I J K : Set Point)
    (hI : ConstantOn g I) (hK : ConstantOn g K)
    (hvalid : ∀ y ∈ J, ∃ x ∈ I, x+y ∈ K) : ConstantOn g J := by
  obtain ⟨a,ha⟩ := hI
  obtain ⟨c,hc⟩ := hK
  refine ⟨c-a,?_⟩
  intro y hy
  obtain ⟨x,hx,hxy⟩ := hvalid y hy
  have he := hc (x+y) hxy
  rw [map_add,ha x hx] at he
  linarith

def ParallelRule (d : EdgeDirection) (a b c : FaceKind) : Prop :=
  (a=edgeKind d → b=edgeKind d → c= .vertex ∨ c=edgeKind d) ∧
  (a=edgeKind d → c=edgeKind d → b= .vertex ∨ b=edgeKind d) ∧
  (b=edgeKind d → c=edgeKind d → a= .vertex ∨ a=edgeKind d)

lemma valid_parallel_rule (q : ℕ) (hq : 0 < q) (I J K : GridFace)
    (hv : (FaceTriple.mk I J K).Valid q) (d : EdgeDirection) :
    ParallelRule d I.kind J.kind K.kind := by
  have hI : I.kind=edgeKind d → ConstantOn (edgeNormal d) (I.carrier q) :=
    fun h => (normal_constant_iff_kind q hq I d).mpr (Or.inr h)
  have hJ : J.kind=edgeKind d → ConstantOn (edgeNormal d) (J.carrier q) :=
    fun h => (normal_constant_iff_kind q hq J d).mpr (Or.inr h)
  have hK : K.kind=edgeKind d → ConstantOn (edgeNormal d) (K.carrier q) :=
    fun h => (normal_constant_iff_kind q hq K d).mpr (Or.inr h)
  refine ⟨?_,?_,?_⟩
  · intro hi hj
    apply (normal_constant_iff_kind q hq K d).mp
    exact constant_normal_sum _ _ _ _ (hI hi) (hJ hj) hv.2.2
  · intro hi hk
    apply (normal_constant_iff_kind q hq J d).mp
    exact constant_normal_difference _ _ _ _ (hI hi) (hK hk) hv.2.1
  · intro hj hk
    apply (normal_constant_iff_kind q hq I d).mp
    apply constant_normal_difference _ _ _ _ (hJ hj) (hK hk)
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hv.1 x hx
    exact ⟨y,hy,by simpa only [add_comm] using hxy⟩

/-- The seven families in the paper, expressed without choosing a permutation.
A vertex forces the two other kinds to agree. With no vertex, either all
kinds agree, or every pair of edges has different directions; the remaining
arguments are triangles. This is exactly the listed case distinction. -/
def AllowedKinds (a b c : FaceKind) : Prop :=
  (a= .vertex ∧ b=c) ∨ (b= .vertex ∧ a=c) ∨ (c= .vertex ∧ a=b) ∨
  (a ≠ .vertex ∧ b ≠ .vertex ∧ c ≠ .vertex ∧
    ((a=b ∧ b=c) ∨
      ((a= .triangle ∨ b= .triangle ∨ a ≠ b) ∧
       (a= .triangle ∨ c= .triangle ∨ a ≠ c) ∧
       (b= .triangle ∨ c= .triangle ∨ b ≠ c))))

set_option maxRecDepth 4096 in
lemma classify_kinds (a b c : FaceKind)
    (ha : a= .vertex → b=c) (hb : b= .vertex → a=c) (hc : c= .vertex → a=b)
    (hp : ∀ d, ParallelRule d a b c) : AllowedKinds a b c := by
  have hH := hp .horizontal
  have hV := hp .vertical
  have hD := hp .diagonal
  clear hp
  cases a <;> cases b <;> cases c <;>
    simp_all [AllowedKinds,ParallelRule,edgeKind]

/-- Complete face-type classification for the original additive relations
that define W_Sigma. It uses only geometric validity and q > 0. -/
theorem valid_face_classification (q : ℕ) (hq : 0 < q) (r : FaceTriple)
    (hv : r.Valid q) : AllowedKinds r.first.kind r.second.kind r.third.kind := by
  rcases r with ⟨I,J,K⟩
  apply classify_kinds I.kind J.kind K.kind
  · intro hi
    obtain ⟨i,j,rfl⟩ := (kind_vertex_iff I).mp hi
    exact valid_vertex_first_kind q hq i j J K hv
  · intro hj
    obtain ⟨i,j,rfl⟩ := (kind_vertex_iff J).mp hj
    exact valid_vertex_first_kind q hq i j I K (FaceTriple.Valid.swap q I _ K hv)
  · intro hk
    obtain ⟨i,j,rfl⟩ := (kind_vertex_iff K).mp hk
    exact valid_vertex_sum_kind q hq i j I J hv
  · exact valid_parallel_rule q hq I J K hv

end Equivariant
