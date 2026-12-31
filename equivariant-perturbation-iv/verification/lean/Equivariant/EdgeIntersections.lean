import Equivariant.GridSkeleton

namespace Equivariant

lemma no_integer_strict_cell (i k : ℤ) (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    (i:ℝ)+t ≠ (k:ℝ) := by
  intro he
  have h1 : (i:ℝ) < k := by linarith [ht.1]
  have h2 : (k:ℝ) < (i:ℝ)+1 := by linarith [ht.2]
  have h1' : i < k := by exact_mod_cast h1
  have h2' : k < i+1 := by exact_mod_cast h2
  omega

/-- An interior point of a coarse edge belongs to no other coarse edge.
This includes the endpoints of the second edge. -/
theorem edge_interior_unique (q : ℕ) (hq : 0 < q) (i j k l : ℤ)
    (d e : EdgeDirection) (t r : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hr : r ∈ Set.Icc (0:ℝ) 1)
    (he : edgePoint q i j d t=edgePoint q k l e r) : i=k ∧ j=l ∧ d=e ∧ t=r := by
  have hscale := congrArg (fun x : Point => (q:ℝ) • x) he
  rw [edgePoint_scaled q hq,edgePoint_scaled q hq] at hscale
  have h1 := congrArg Prod.fst hscale
  have h2 := congrArg Prod.snd hscale
  cases d <;> cases e <;> simp [edgeVector] at h1 h2
  · have hi := integer_cell_unique i k ((i:ℝ)+t) (by linarith [ht.1])
      (by linarith [ht.2]) (by linarith [hr.1]) (by linarith [hr.2])
    subst k
    exact ⟨rfl,by exact_mod_cast h2,rfl,by linarith⟩
  · exact False.elim (no_integer_strict_cell i k t ht h1)
  · exfalso
    apply no_integer_strict_cell (i+j) (k+l) t ht
    push_cast
    linarith
  · exact False.elim (no_integer_strict_cell j l t ht h2)
  · have hj := integer_cell_unique j l ((j:ℝ)+t) (by linarith [ht.1])
      (by linarith [ht.2]) (by linarith [hr.1]) (by linarith [hr.2])
    subst l
    exact ⟨by exact_mod_cast h1,rfl,rfl,by linarith⟩
  · exfalso
    apply no_integer_strict_cell (i+j) (k+l) t ht
    push_cast
    linarith
  · exfalso
    apply no_integer_strict_cell i (i+j-l) t ht
    push_cast
    linarith
  · exact False.elim (no_integer_strict_cell i k t ht h1)
  · have hi := integer_cell_unique i k ((i:ℝ)+t) (by linarith [ht.1])
      (by linarith [ht.2]) (by linarith [hr.1]) (by linarith [hr.2])
    subst k
    have ht' : t=r := by linarith
    refine ⟨rfl,?_,rfl,ht'⟩
    have hj : (j:ℝ)=l := by linarith
    exact_mod_cast hj

end Equivariant
