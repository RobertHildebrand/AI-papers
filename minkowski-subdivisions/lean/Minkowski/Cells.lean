import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Cells are closed sets in the intended interpretation. None of the
set-theoretic implications below need topology or a dimension bound. -/
open scoped Pointwise
namespace Minkowski
variable {X : Type*} {P : Set (Set X)} {S T : Set X}

def Tiled (P : Set (Set X)) (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ C ∈ P, x ∈ C ∧ C ⊆ S

def Covers (P : Set (Set X)) := ∀ x, ∃ C ∈ P, x ∈ C

def Meets (P : Set (Set X)) :=
  ∀ I ∈ P, ∀ J ∈ P, Tiled P (I ∩ J)

theorem cell (h : S ∈ P) : Tiled P S := fun _ hx => ⟨S,h,hx,Set.Subset.rfl⟩

theorem point (x : X) : Tiled P {x} ↔ {x} ∈ P := by
  refine ⟨fun h => ?_, cell⟩
  obtain ⟨C,hC,hx,hsub⟩ := h x rfl
  rwa [Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hx)] at hC

theorem Tiled.meet (hs : Tiled P S) (ht : Tiled P T) (hm : Meets P) :
    Tiled P (S ∩ T) := by
  rintro x ⟨hx,hy⟩
  obtain ⟨I,hI,hi,si⟩ := hs x hx
  obtain ⟨J,hJ,hj,sj⟩ := ht x hy
  obtain ⟨C,hC,hc,sc⟩ := hm I hI J hJ x ⟨hi,hj⟩
  exact ⟨C,hC,hc,fun y h => ⟨si (sc h).1,sj (sc h).2⟩⟩

theorem tiled_all {ι : Type*} [Finite ι] (hm : Meets P) (hc : Covers P)
    (F : ι → Set X) (h : ∀ i, Tiled P (F i)) :
    Tiled P {x | ∀ i, x ∈ F i} := by
  classical
  have aux (s : Finset ι) : Tiled P {x | ∀ i ∈ s, x ∈ F i} := by
    induction s using Finset.induction_on with
    | empty =>
      intro x _
      obtain ⟨C,c,hx⟩ := hc x
      exact ⟨C,c,hx,by simp⟩
    | @insert i s _ ih =>
      convert (h i).meet ih hm using 1
      ext x
      simp
  let := Fintype.ofFinite ι
  simpa using aux Finset.univ

variable [AddCommGroup X]
def AddClosed (P : Set (Set X)) :=
  ∀ I ∈ P, ∀ J ∈ P, Tiled P (I + J)

theorem Tiled.plus (hs : Tiled P S) (ht : Tiled P T) (ha : AddClosed P) :
    Tiled P (S + T) := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨I,hI,hi,si⟩ := hs x hx
  obtain ⟨J,hJ,hj,sj⟩ := ht y hy
  obtain ⟨C,hC,hc,sc⟩ := ha I hI J hJ _ ⟨x,hi,y,hj,rfl⟩
  refine ⟨C,hC,hc,fun z hz => ?_⟩
  obtain ⟨a,p,b,q,e⟩ := sc hz
  exact ⟨a,si p,b,sj q,e⟩

def Ext (I J K : Set X) := {p : X × X | p.1 ∈ I ∧ p.2 ∈ J ∧ p.1+p.2 ∈ K}
def total (p : X × X) := p.1+p.2

theorem projections (I J K : Set X) :
    Prod.fst '' Ext I J K = I ∩ (K + -J) ∧
    Prod.snd '' Ext I J K = J ∩ (K + -I) ∧
    total '' Ext I J K = K ∩ (I + J) := by
  refine ⟨?_,?_,?_⟩ <;> ext x <;> constructor
  · rintro ⟨⟨u,v⟩,⟨hu,hv,h⟩,rfl⟩
    exact ⟨hu,u+v,h,-v,by simpa using hv,by simp⟩
  · rintro ⟨hi,z,hz,v,hv,rfl⟩
    exact ⟨(z+v,-v),⟨hi,hv,by simpa using hz⟩,rfl⟩
  · rintro ⟨⟨u,v⟩,⟨hu,hv,h⟩,rfl⟩
    exact ⟨hv,u+v,h,-u,by simpa using hu,by simp [add_comm u v]⟩
  · rintro ⟨hj,z,hz,u,hu,rfl⟩
    exact ⟨(-u,z+u),⟨hu,hj,by simpa [add_comm (-u)] using hz⟩,rfl⟩
  · rintro ⟨⟨u,v⟩,⟨hu,hv,h⟩,rfl⟩
    exact ⟨h,u,hu,v,hv,rfl⟩
  · rintro ⟨hk,u,hu,v,hv,rfl⟩
    exact ⟨(u,v),⟨hu,hv,hk⟩,rfl⟩

theorem projection_test (hc : Covers P) (hm : Meets P) :
    AddClosed P ↔ ∀ I ∈ P, ∀ J ∈ P, ∀ K ∈ P, Tiled P (total '' Ext I J K) := by
  constructor
  · intro ha I hi J hj K hk
    rw [(projections I J K).2.2]
    exact (cell hk).meet (ha I hi J hj) hm
  · intro h I hi J hj x hx
    obtain ⟨K,hk,hxk⟩ := hc x
    have u := h I hi J hj K hk
    rw [(projections I J K).2.2] at u
    obtain ⟨C,hC,c,s⟩ := u x ⟨hxk,hx⟩
    exact ⟨C,hC,c,fun _ a => (s a).2⟩

end Minkowski
