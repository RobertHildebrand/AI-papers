import ProfileBounds
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def inum (Q : J → ℕ) :=
  (rect Q).powerset.sup (fun A => (irreducibles Q (hull A)).card)

theorem grid_max {H : ℕ} {q : I → ℕ} (hH : 1 ≤ H) (hq : ∀ i, 0 < q i)
    (hm : ∀ i, q i ≤ H) {C : ℝ} (ha : Andrews (Fintype.card I+1) C) :
    ∃ s, (∀ t, cost q H s ≤ cost q H t) ∧
      cost q H s ≤ constD (Fintype.card I) * vnum (rect (sides q H)) ∧
      vnum (rect (sides q H)) ≤ inum (sides q H) ∧
      (inum (sides q H):ℝ) ≤ ((Fintype.card I:ℝ)+1)^(Fintype.card I+1)*(C*cost q H s) := by
  obtain ⟨s,hs,hc,_⟩ := grid_bounds hH hq hm ha
  obtain ⟨B,hb,hv⟩ := irred_witness (sides q H)
  refine ⟨s,hs,hc,hv.trans (le_sup (f:=fun A => (irreducibles (sides q H) (hull A)).card)
    (mem_powerset.mpr hb)),?_⟩
  obtain ⟨A,_,he⟩ := exists_max_image (rect (sides q H)).powerset
    (fun A => (irreducibles (sides q H) (hull A)).card) ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  exact (Nat.cast_le.mpr (Finset.sup_le he)).trans
    (all_irred ha (hull A) (convex_convexHull ℝ _) s)

def attainable (K : ℕ) (m : J → ℕ) (o : J) (r : ℕ) : Prop :=
  ∃ (N : Type) (_inst : Fintype N) (A : Finset (N → ℝ)) (c : J → N → ℤ) (D : Set (J → ℝ)),
    A.Nonempty ∧ A ⊆ rect (fun _ => K+1) ∧ Profile c o m ∧
    D.Nonempty ∧ Convex ℝ D ∧ (∀ t ∈ D, t o = 1) ∧
    (criticalRegions A c D).ncard = r

theorem lp_max (K : ℕ) (hK : 0 < K) (m : Option I → ℕ) (o : Option I)
    (hp : ∀ i ∈ sl o, 0 < m i) (H : ℕ) (q : I → ℕ)
    (hh : H = K*m none + 1) (hs : ∀ i, q i = K*m (some i) + 1)
    (hm : ∀ i, q i ≤ H) {C : ℝ} (ha : Andrews (Fintype.card I+1) C) :
    ∃ s R, (∀ t, cost q H s ≤ cost q H t) ∧
      IsGreatest {r | attainable K m o r} R ∧
      cost q H s ≤ constD (Fintype.card I)*2^(Fintype.card I+1)*(R:ℝ) ∧
      (R:ℝ) ≤ C*cost q H s := by
  obtain ⟨s,l,P,hmin,hn,hP,prof,_,_,hlo⟩ := lp_lower 0 K hK m o hp H q hh hs hm
  let r := (critical P (mat l) (chart o false)).ncard
  have hr : attainable K m o r := by
    refine ⟨Col l,inferInstance,P,mat l,chart o false,hn,hP,prof,⟨fun _ => 1,rfl,by simp⟩,
      ?_,fun _ ht => ht.1,regions_equal _ _ _⟩
    intro x hx y hy a b _ _ he
    exact ⟨by simp [hx.1,hy.1,he],by simp⟩
  have bound (n) (h : attainable K m o n) : (n:ℝ) ≤ C*cost q H s := by
    obtain ⟨N,fi,A,c,D,h1,h2,h3,_,_,_,rfl⟩ := h
    rw [regions_equal]
    exact (lp_upper ha h3 (fun j => by cases j with
      | none => exact hh
      | some i => exact hs i) h1 h2 D s).2
  let B := (range (⌊C*cost q H s⌋₊+1)).filter (attainable K m o)
  have mem (n) (h : attainable K m o n) : n ∈ B :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (bound n h))),h⟩
  obtain ⟨R,hR,hmax⟩ := exists_max_image B id ⟨r,mem r hr⟩
  have h : attainable K m o R := (mem_filter.mp hR).2
  refine ⟨s,R,hmin,⟨h,fun n h' => hmax n (mem n h')⟩,?_,bound R h⟩
  exact (hlo false).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hmax r (mem r hr)))
    (by unfold constD; positivity))
end Grid
