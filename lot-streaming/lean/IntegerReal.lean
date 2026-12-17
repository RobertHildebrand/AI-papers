import Eta
import Best
noncomputable section
open ContinuousLot Finset
namespace FloorReal
inductive Path (m : ℕ) (p t y : ℝ) (strict : Bool) : ℕ → List ℝ → Prop
| start : Path m p t y strict 0 (List.replicate m 0)
| more {j l r} {x z : ℝ} {rest} (prev : Path m p t y strict j l)
    (pick : l.Perm (x::rest)) (put : r.Perm (z::rest))
    (whole : ∃ i : ℕ, z = i) (inc : x ≤ z) (pos : strict = true → x < z)
    (bound : z ≤ (y+l.sum+j*t)/p) : Path m p t y strict (j+1) r

variable {m n : ℕ} {p t y : ℝ} {l : List ℝ} {b : Bool}
theorem boost (hp : 0 < p) (h : Path m p t y b n l) {v : ℝ} (le : y ≤ v) :
    Path m p t v b n l := by
  induction h with
  | start => exact .start
  | more _ pick put whole inc pos bound ih =>
    exact .more ih pick put whole inc pos (le_trans bound
      ((div_le_div_iff_of_pos_right hp).mpr (by linarith)))

theorem compress (hp : 0 < p) (ht : 0 ≤ t) (h : Path m p t y false n l) :
    ∃ k v r, k ≤ n ∧ y ≤ v ∧ v+k*t = y+n*t ∧ l.Perm r ∧ Path m p t v true k r := by
  induction h with
  | start => exact ⟨0,y,_,le_rfl,le_rfl,rfl,.refl _,.start⟩
  | @more j l r x z rest _ pick put whole inc pos bound ih =>
    obtain ⟨k,v,a,le,hv,e,perm,path⟩ := ih
    rcases inc.eq_or_lt with eq|lt
    · subst z
      exact ⟨k,v+t,a,by omega,by linarith,by push_cast; linarith,
        put.trans (pick.symm.trans perm),boost hp path (by linarith)⟩
    · refine ⟨k+1,v,r,by omega,hv,by push_cast; linarith,.refl _,
        .more path (perm.symm.trans pick) put whole lt.le (fun _ => lt) ?_⟩
      rw [← perm.sum_eq,show v+l.sum+k*t = y+l.sum+j*t by linarith]
      exact bound

theorem cmono (m : ℕ) (hp : 0 < p) (ht : 0 ≤ t) (y : ℝ) :
    Monotone (C m p t y) := by
  intro i j le
  apply Nat.cast_le.mpr
  apply Nat.floor_mono
  unfold w
  rw [div_le_div_iff_of_pos_right hp]
  linarith [monoN m p t hp ht y le,mul_le_mul_of_nonneg_right
    ((Nat.cast_le (α := ℝ)).mpr le) ht]

theorem upper (hp : 0 < p) (ht : 0 ≤ t) (h : Path m p t y b n l) :
    l.sum ≤ G m p t y n := by
  have aux : ∃ f, Trace m n f (C m p t y) ∧ f n = l := by
    induction h with
    | start => exact ⟨fun _ => List.replicate m 0,⟨rfl,by simp⟩,rfl⟩
    | @more j l r x z rest _ pick put whole inc pos bound ih =>
      obtain ⟨f,hf,eqf⟩ := ih
      have u := windowBound hf (cmono m hp ht y) (Nat.cast_nonneg _)
      rw [eqf,← eq] at u
      refine ⟨fun i => if i ≤ j then f i else r,⟨by simp [hf.1],?_⟩,by simp⟩
      intro i hi
      by_cases e : i < j
      · simpa [e.le,show i+1 ≤ j by omega] using hf.2 i e
      have e' : i = j := by omega
      subst i
      simp only [le_refl,ite_true,Nat.not_succ_le_self,ite_false,eqf]
      refine ⟨x,z,rest,pick,put,inc,?_⟩
      obtain ⟨k,rfl⟩ := whole
      apply Nat.cast_le.mpr
      apply Nat.le_floor
      exact le_trans bound ((div_le_div_iff_of_pos_right hp).mpr (by linarith))
  obtain ⟨f,hf,rfl⟩ := aux
  rw [eq]
  exact windowBound hf (cmono m hp ht y) (Nat.cast_nonneg _)

theorem integral (m : ℕ) (p t y : ℝ) (k : ℕ) : ∃ u : ℕ, G m p t y k = u := by
  rw [eq]
  unfold roll C
  generalize Ico (k-m) k = s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ne ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨⌊w m p t y a⌋₊+u,by rw [sum_insert ne,hu,Nat.cast_add]⟩

theorem attain (hm : 0 < m) (hp : 0 < p) (ht : 0 ≤ t) (hy : 0 ≤ y)
    {U : ℕ} (h : (U:ℝ) ≤ G m p t y n) :
    ∃ k ≤ n, ∃ r, Path m p t y false k r ∧ r.sum = U := by
  let c := C m p t y
  have q (j : ℕ) : (queue m j c).sum = G m p t y j :=
    (countQ hm c j).trans (eq m p t y j).symm
  have room (j : ℕ) : c j ≤ (y+(queue m j c).sum+j*t)/p := by
    rw [q]
    apply Nat.floor_le
    unfold w
    have e := monoN m p t hp ht y (Nat.zero_le j)
    rw [zero] at e
    exact div_nonneg (by positivity) hp.le
  have path (j : ℕ) : Path m p t y false j (queue m j c) := by
    induction j with
    | zero => rw [emptyQ]; exact .start
    | succ j ih =>
      obtain ⟨r,e,f⟩ := transition hm j c
      refine .more ih (List.Perm.of_eq e) f ⟨_,rfl⟩ ?_ (by simp) (room j)
      split
      · exact Nat.cast_nonneg _
      · exact cmono m hp ht y (Nat.sub_le _ _)
  induction n with
  | zero =>
    refine ⟨0,le_rfl,_,path 0,?_⟩
    rw [q,zero]; rw [zero] at h; exact le_antisymm (Nat.cast_nonneg _) h
  | succ n ih =>
    by_cases e : (U:ℝ) ≤ G m p t y n
    · obtain ⟨k,hk,r,a,b⟩ := ih e
      exact ⟨k,by omega,r,a,b⟩
    obtain ⟨r,l0,l1⟩ := transition hm n c
    let x := if n < m then (0:ℝ) else c (n-m)
    have a : G m p t y n = x + r.sum := by rw [← q,l0,List.sum_cons]
    have b : G m p t y (n+1) = c n+r.sum := by rw [← q,l1.sum_eq,List.sum_cons]
    have ix : ∃ i : ℕ, x = i := by
      unfold x; split
      · exact ⟨0,by simp⟩
      · exact ⟨_,rfl⟩
    obtain ⟨u,hu⟩ := integral m p t y n
    obtain ⟨i,hi⟩ := ix
    have eqz : (U:ℝ)-r.sum = ((U+i-u:ℕ):ℝ) := by
      have hle : u ≤ U := Nat.cast_le (α := ℝ) |>.mp (by linarith)
      rw [Nat.cast_sub (by omega),Nat.cast_add]; linarith
    refine ⟨n+1,le_rfl,((U:ℝ)-r.sum)::r,?_,by simp⟩
    refine .more (path n) (List.Perm.of_eq l0) (.refl _) ⟨_,eqz⟩ ?_ (by simp) ?_
    · change x ≤ _; linarith
    · linarith [room n]
#print axioms attain
#print axioms upper
#print axioms compress
end FloorReal
