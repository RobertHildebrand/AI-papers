import Minkowski.Planar
open scoped Pointwise
namespace Minkowski
variable {ι : Type*}
structure Pair (ι : Type*) where
  i : ι
  j : ι
  s : ℝ

def Pair.touches (e : Pair ι) (i : ι) := i = e.i ∨ i = e.j
def Pair.val (e : Pair ι) (x : Vec ι) := x e.i - e.s * x e.j

structure Matching (E : Set (Pair ι)) : Prop where
  distinct : ∀ e ∈ E, e.i ≠ e.j
  sign : ∀ e ∈ E, e.s = 1 ∨ e.s = -1
  disjoint : ∀ e ∈ E, ∀ f ∈ E, ∀ i, e.touches i → f.touches i → e = f

/-- Product of unit and signed triangular grids, specified by its closed faces. -/
def Box (E : Set (Pair ι)) (x : Vec ι) : Set (Vec ι) :=
  {y | (∀ i, Near (x i) (y i)) ∧ ∀ e ∈ E, Near (e.val x) (e.val y)}
def ProductGrid (E : Set (Pair ι)) := Set.range (Box E)

theorem Near.trans {x y z : ℝ} (h : Near x y) (g : Near y z) : Near x z :=
  fun n => ⟨(g n).1 ∘ (h n).1, (g n).2 ∘ (h n).2⟩

variable {E : Set (Pair ι)} {x y z : Vec ι}
theorem box_self (E : Set (Pair ι)) (x : Vec ι) : x ∈ Box E x :=
  ⟨fun _ => Near.refl _,fun _ _ => Near.refl _⟩

theorem box_sub (h : y ∈ Box E x) : Box E y ⊆ Box E x :=
  fun _ g => ⟨fun i => (h.1 i).trans (g.1 i),fun e he => (h.2 e he).trans (g.2 e he)⟩

theorem box_inv (E : Set (Pair ι)) (x : Vec ι) : -Box E x = Box E (-x) := by
  have H {u v : Vec ι} (h : v ∈ Box E u) : -v ∈ Box E (-u) := by
    refine ⟨fun i => (h.1 i).neg,fun e he => ?_⟩
    convert (h.2 e he).neg using 1 <;> simp [Pair.val] <;> ring
  ext y
  rw [Set.mem_neg]
  exact ⟨fun h => by simpa using H h,fun h => by simpa using H h⟩

private theorem split_pair (e : Pair ι) (ne : e.i ≠ e.j) (sign : e.s = 1 ∨ e.s = -1)
    (h : ∀ i, Near (x i+y i) (z i)) (g : Near (e.val (x+y)) (e.val z)) :
    ∃ u : Vec ι, (∀ i, e.touches i → Near (x i) (u i) ∧ Near (y i) (z i-u i)) ∧
      Near (e.val x) (e.val u) ∧ Near (e.val y) (e.val (z-u)) := by
  classical
  rcases sign with s|s
  · simp only [Pair.val,Pi.add_apply,s,one_mul] at g
    obtain ⟨p,q,hp,hq,h1,h2⟩ := split_two (h e.i) (h e.j) g
    refine ⟨fun i => if i = e.i then p else q,?_,?_,?_⟩
    · rintro i (rfl|rfl) <;> simp [hp,hq,Ne.symm ne]
    · simpa [Pair.val,s,Ne.symm ne]
    · simpa [Pair.val,s,Ne.symm ne]
  · have h' : Near (-x e.j + -y e.j) (-z e.j) := by simpa only [neg_add] using (h e.j).neg
    have g' : Near ((x e.i+y e.i)-(-x e.j + -y e.j)) (z e.i - -z e.j) := by
      convert g using 1 <;> simp [Pair.val,s]; ring
    obtain ⟨p,q,hp,hq,h1,h2⟩ := split_two (h e.i) h' g'
    refine ⟨fun i => if i = e.i then p else -q,?_,?_,?_⟩
    · intro i hi
      rcases hi with h0|h0
      · simpa [h0] using hp
      · simp only [h0,ite_eq_right (Ne.symm ne)]
        exact ⟨by simpa using hq.1.neg,by convert hq.2.neg using 1 <;> ring⟩
    · simpa [Pair.val,s,Ne.symm ne] using h1
    · convert h2 using 1 <;> simp [Pair.val,s,Ne.symm ne]; ring

theorem Matching.split (m : Matching E) (h : z ∈ Box E (x+y)) :
    ∃ u ∈ Box E x, z-u ∈ Box E y := by
  classical
  have H : ∀ i, Near (x i+y i) (z i) := h.1
  choose a ha using fun i => split_one (H i)
  choose b hb using fun e : E => split_pair e.val (m.distinct _ e.property)
    (m.sign _ e.property) H (h.2 _ e.property)
  let u : Vec ι := fun i => if p : ∃ e : E, e.val.touches i then b p.choose i else a i
  have eq (e : E) (i : ι) (he : e.val.touches i) : u i = b e i := by
    have hp : ∃ f : E, f.val.touches i := ⟨e,he⟩
    have hq : hp.choose = e := Subtype.ext (m.disjoint _ hp.choose.property _ e.property i hp.choose_spec he)
    simp only [u,dite_eq_left hp,hq]
  have hu (i : ι) : Near (x i) (u i) ∧ Near (y i) (z i-u i) := by
    by_cases p : ∃ e : E, e.val.touches i
    · obtain ⟨e,he⟩ := p
      rw [eq e i he]
      exact (hb e).1 i he
    · simpa only [u,dite_eq_right p] using ha i
  have Hpair (e : E) : Near (e.val.val x) (e.val.val u) ∧
      Near (e.val.val y) (e.val.val (z-u)) := by
    simp only [Pair.val,Pi.sub_apply,eq e e.val.i (Or.inl rfl),eq e e.val.j (Or.inr rfl)]
    exact (hb e).2
  exact ⟨u,⟨fun i => (hu i).1,fun e he => (Hpair ⟨e,he⟩).1⟩,
    fun i => (hu i).2,fun e he => (Hpair ⟨e,he⟩).2⟩

def GroupProperty {X : Type*} [AddCommGroup X] (P : Set (Set X)) :=
  ({0} : Set X) ∈ P ∧ (∀ C ∈ P, -C ∈ P) ∧ AddClosed P

theorem Matching.group (m : Matching E) : GroupProperty (ProductGrid E) := by
  refine ⟨⟨0,?_⟩,?_,?_⟩
  · ext u
    constructor
    · intro h
      change u = 0
      funext i
      have e := h.1 i 0
      simpa using le_antisymm (e.1 (by simp)) (e.2 (by simp))
    · rintro rfl
      exact box_self _ _
  · rintro _ ⟨x,rfl⟩
    exact ⟨-x,(box_inv E x).symm⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _ ⟨p,hp,q,hq,rfl⟩
    refine ⟨Box E (p+q),⟨_,rfl⟩,box_self _ _,fun z hz => ?_⟩
    obtain ⟨u,hu,hv⟩ := m.split hz
    exact ⟨u,box_sub hp hu,z-u,box_sub hq hv,add_sub_cancel _ _⟩
end Minkowski
