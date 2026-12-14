import Minkowski.Chains
namespace Minkowski
variable {ι : Type*}
/-- All coordinate and coordinate-difference strips, including degenerate strips. -/
def BraidFace (x : Vec ι) : Set (Vec ι) :=
  {u | (∀ i, Near (x i) (u i)) ∧ ∀ i j, Near (x i - x j) (u i - u j)}

theorem braid_self (x : Vec ι) : x ∈ BraidFace x :=
  ⟨fun _ => Near.refl _,fun _ _ => Near.refl _⟩

def BraidVertex (x y : Vec ι) :=
  Ext (BraidFace x) (BraidFace y) (BraidFace (x+y)) = {(x,y)}

theorem near_fixed {x y : ℝ} (h : Near x y) {n : ℤ} (e : x = n) : y = n :=
  le_antisymm ((h n).1 e.le) ((h n).2 e.ge)

theorem read_labels (a : ι → ℕ) (d : ℕ) {x u : Vec ι}
    (hx : ∀ i, x i = (a i:ℝ)/d) (h : u ∈ BraidFace x) :
    ∃ f : ℕ → ℝ, f 0 = 0 ∧ ∀ i, f (a i) = u i := by
  classical
  let f : ℕ → ℝ := fun n => if p : ∃ i, a i = n then u p.choose else 0
  refine ⟨f,?_,?_⟩
  · by_cases p : ∃ i, a i = 0
    · simp only [f,dite_eq_left p]
      simpa using near_fixed (h.1 p.choose) (n:=0) (by simp [hx,p.choose_spec])
    · simp only [f,dite_eq_right p]
  · intro i
    have p : ∃ j, a j = a i := ⟨i,rfl⟩
    simp only [f,dite_eq_left p]
    have q := near_fixed (h.2 p.choose i) (n:=0) (by simp [hx,p.choose_spec])
    rw [Int.cast_zero] at q
    exact sub_eq_zero.mp q

namespace Chains
theorem enumerate {S : Table} (one : (1,0) ∈ S) {k : ℕ} (bound : S.card ≤ k) :
    ∃ p : Fin k → ℕ × ℕ, (∀ i, p i ∈ S) ∧ ∀ q ∈ S, ∃ i, p i = q := by
  classical
  let p : Fin k → ℕ × ℕ :=
    fun i => if h : i.val < S.card then (S.equivFin.symm ⟨i.val,h⟩).val else (1,0)
  refine ⟨p,fun i => ?_,fun q hq => ?_⟩
  · unfold p
    split
    · exact Subtype.property _
    · exact one
  · let j := S.equivFin ⟨q,hq⟩
    refine ⟨Fin.castLE bound j,?_⟩
    have eq : (Fin.castLE bound j).val < S.card := j.isLt
    simp only [p,dite_eq_left eq]
    exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨q,hq⟩)

theorem realize_vertex {S : Table} {k d : ℕ} (one : (1,0) ∈ S) (bound : S.card ≤ k)
    (rig : Rigid S) (target : Has S d) (pos : 0 < d) :
    ∃ (x y : Vec (Fin k)) (i : Fin k), BraidVertex x y ∧ x i = 1/(d:ℝ) := by
  obtain ⟨p,inside,onto⟩ := enumerate one bound
  obtain ⟨i,pi⟩ := onto (1,0) one
  let x : Vec (Fin k) := fun j => ((p j).1:ℝ)/d
  let y : Vec (Fin k) := fun j => ((p j).2:ℝ)/d
  have sum (j) : (x+y) j = (((p j).1+(p j).2 : ℕ):ℝ)/d := by
    simp [x,y,add_div]
  refine ⟨x,y,i,?_,by simp [x,pi]⟩
  apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr (show (x,y) ∈ Ext (BraidFace x) (BraidFace y) (BraidFace (x+y)) from ⟨braid_self _,braid_self _,braid_self _⟩))
  rintro ⟨u,v⟩ ⟨hu,hv,hz⟩
  obtain ⟨f,f0,fx⟩ := read_labels (fun j => (p j).1) d (x:=x) (u:=u) (fun _ => rfl) hu
  obtain ⟨g,g0,gy⟩ := read_labels (fun j => (p j).2) d (x:=y) (u:=v) (fun _ => rfl) hv
  obtain ⟨h,_,hz'⟩ := read_labels (fun j => (p j).1+(p j).2) d (u:=u+v) sum hz
  have rule : Rules S f g h := by
    refine ⟨f0,g0,?_⟩
    intro q hq
    obtain ⟨j,rfl⟩ := onto q hq
    rw [fx,gy,hz']; rfl
  have nd : (d:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have dh : h d = 1 := by
    obtain ⟨q,hq,e⟩ := target
    obtain ⟨j,rfl⟩ := onto q hq
    have q1 := near_fixed (show Near ((x+y) j) ((u+v) j) from hz.1 j)
      (n:=1) (by rw [sum,e,div_self nd,Int.cast_one])
    simpa [← hz' j,e] using q1
  have base : f 1 = 1/(d:ℝ) := by
    apply (eq_div_iff nd).mpr
    rw [mul_comm,← rig.value target rule,dh]
  change (u,v) = (x,y)
  apply Prod.ext
  · change u = x
    funext j
    rw [← fx j,(rig f g h rule _ (inside j)).1,base]
    simp [x,div_eq_mul_inv]
  · change v = y
    funext j
    rw [← gy j,(rig f g h rule _ (inside j)).2,base]
    simp [y,div_eq_mul_inv]

theorem Chain.vertex {l d k : ℕ} {D : Finset ℕ} (c : Chain l D) (hd : d ∈ D) (pos : 0 < d)
    (b : max 1 (3*l) ≤ k) :
    ∃ (x y : Vec (Fin k)) (i : Fin k), BraidVertex x y ∧ x i = 1/(d:ℝ) := by
  obtain ⟨S,bound,one,rig,all⟩ := c.realize
  exact realize_vertex one (bound.trans b) rig (all d hd) pos

theorem all_denominators {m d k : ℕ} (pos : 0 < d) (bound : d ≤ 2^m)
    (dim : 6*m ≤ k) (hk : 0 < k) :
    ∃ (x y : Vec (Fin k)) (i : Fin k), BraidVertex x y ∧ x i = 1/(d:ℝ) := by
  obtain ⟨l,D,c,hd,b⟩ := binary m d pos bound
  exact c.vertex hd pos (by omega)

def CommonGrid (k Q : ℕ) :=
  ∀ x y : Vec (Fin k), BraidVertex x y → ∀ i, ∃ n : ℤ, (Q:ℝ)*x i = n

theorem common_divisibility {m d k Q : ℕ} (cg : CommonGrid k Q)
    (pos : 0 < d) (bound : d ≤ 2^m) (dim : 6*m ≤ k) (hk : 0 < k) : d ∣ Q := by
  obtain ⟨x,y,i,hv,e⟩ := all_denominators pos bound dim hk
  obtain ⟨n,en⟩ := cg x y hv i
  rw [e,← mul_div_assoc,mul_one] at en
  have ne : (d:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  apply Int.natCast_dvd_natCast.mp
  refine ⟨n,?_⟩
  apply Int.cast_injective (α:=ℝ)
  simpa [mul_comm] using (div_eq_iff ne).mp en
end Chains
end Minkowski
