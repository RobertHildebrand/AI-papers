import Minkowski.Planar
namespace Minkowski.Chains
abbrev Table := Finset (ℕ × ℕ)
def Has (S : Table) (d : ℕ) := ∃ p ∈ S, p.1+p.2 = d
def Rules (S : Table) (f g h : ℕ → ℝ) :=
  f 0 = 0 ∧ g 0 = 0 ∧ ∀ p ∈ S, f p.1 + g p.2 = h (p.1+p.2)
def Rigid (S : Table) :=
  ∀ f g h, Rules S f g h → ∀ p ∈ S,
    f p.1 = p.1 * f 1 ∧ g p.2 = p.2 * f 1

theorem Rigid.value {S : Table} (hs : Rigid S) {d : ℕ} (hd : Has S d)
    {f g h} (r : Rules S f g h) : h d = d*f 1 := by
  obtain ⟨p,hp,rfl⟩ := hd
  rw [← r.2.2 p hp,(hs _ _ _ r p hp).1,(hs _ _ _ r p hp).2,Nat.cast_add,add_mul]

def add (S : Table) (a b : ℕ) : Table := insert (a,b) (insert (0,b) (insert (a,0) S))
theorem sub_add (S : Table) (a b : ℕ) : S ⊆ add S a b := by
  intro p hp; simp [add,hp]
theorem card_add (S : Table) (a b : ℕ) : (add S a b).card ≤ S.card + 3 := by
  unfold add
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))))

theorem Rigid.addition {S : Table} (hs : Rigid S) {a b : ℕ}
    (ha : Has S a) (hb : Has S b) : Rigid (add S a b) := by
  intro f g h r p hp
  have old : Rules S f g h := ⟨r.1,r.2.1,fun q hq => r.2.2 q (sub_add S a b hq)⟩
  have A := r.2.2 (a,0) (by simp [add])
  have B := r.2.2 (0,b) (by simp [add])
  simp [r.2.1,hs.value ha old] at A
  simp [r.1,hs.value hb old] at B
  simp only [add,Finset.mem_insert] at hp
  rcases hp with rfl|rfl|rfl|hp
  · exact ⟨A,B⟩
  · simp [r.1,B]
  · simp [r.2.1,A]
  · exact hs _ _ _ old p hp

/-- Each step adds any two previously computed numbers. There is no need to
assume strict growth, or to forbid repeated nodes. -/
inductive Chain : ℕ → Finset ℕ → Prop
| start : Chain 0 {1}
| step {l D a b} : Chain l D → a ∈ D → b ∈ D → Chain (l+1) (insert (a+b) D)

theorem Chain.one {l D} (h : Chain l D) : 1 ∈ D := by
  induction h with
  | start => simp
  | step _ _ _ ih => exact Finset.mem_insert_of_mem ih

theorem Chain.realize {l D} (hc : Chain l D) :
    ∃ S : Table, S.card ≤ max 1 (3*l) ∧ (1,0) ∈ S ∧ Rigid S ∧ ∀ d ∈ D, Has S d := by
  induction hc with
  | start =>
    refine ⟨{(1,0)},by simp,by simp,?_,?_⟩
    · intro f g h r p hp
      simp at hp
      simp [hp,r.2.1]
    · intro d hd
      simp at hd
      exact ⟨(1,0),by simp,by simp [hd]⟩
  | @step l D a b hc ha hb ih =>
    obtain ⟨S,card,one,rig,all⟩ := ih
    refine ⟨add S a b,?_,sub_add S a b one,rig.addition (all a ha) (all b hb),?_⟩
    · by_cases h : l = 0
      · subst l
        have eq : D = {1} := by cases hc; rfl
        have a1 : a = 1 := by simpa [eq] using ha
        subst a
        unfold add
        rw [Finset.insert_eq_of_mem one]
        have c := Finset.card_insert_le (0,b) S
        have d := Finset.card_insert_le (1,b) (insert (0,b) S)
        omega
      · have c := card_add S a b
        omega
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl|hd
      · exact ⟨(a,b),by simp [add],rfl⟩
      obtain ⟨p,hp,e⟩ := all d hd
      exact ⟨p,sub_add S a b hp,e⟩

theorem binary (m d : ℕ) (pos : 0 < d) (bound : d ≤ 2^m) :
    ∃ l D, Chain l D ∧ d ∈ D ∧ l ≤ 2*m := by
  induction m generalizing d with
  | zero =>
    simp at bound
    exact ⟨0,{1},Chain.start,by simp [show d = 1 by omega],by simp⟩
  | succ m ih =>
    by_cases h : d = 1
    · exact ⟨0,{1},Chain.start,by simp [h],by omega⟩
    rw [pow_succ] at bound
    obtain ⟨l,D,c,hd,hl⟩ := ih (d/2) (by omega) (by omega)
    have e := c.step hd hd
    by_cases even : d = d/2 + d/2
    · exact ⟨_,_,e,Finset.mem_insert.mpr (Or.inl even),by omega⟩
    · have e' := e.step (Finset.mem_insert_self _ _) e.one
      exact ⟨_,_,e',Finset.mem_insert.mpr (Or.inl (by omega)),by omega⟩
end Minkowski.Chains
