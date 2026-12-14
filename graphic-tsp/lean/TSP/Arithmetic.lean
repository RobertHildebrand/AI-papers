import TSP.Positive
import TSP.Improvements20261105.GoodPartitionMassBound
import TSP.Improvements20261105.ActualGreedyGateComplement
namespace TSP.Charged
open Graph Chapter05 Chapter06 Chapter10 Improvements20261105 ScoredParameters Finset Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G) {x z : E → ℝ}
theorem part_ramp_small (hs : G.IsSimple) (hz : ∀ e, 0 ≤ z e) (htree : ∀ v, z (d.treeEdge v) = x (d.treeEdge v))
    (v : d.tree.Child) (hv : 1 < edgeSum z (d.backGroup v))
    (hp : UnitPartCapacities G z (d.tree.parent v))
    (A N q μ : ℝ) (hm : 0 ≤ μ) (hA : edgeSum z (d.backGroup v) ≤ A)
    (hN : ∀ e ∈ d.backGroup v, z e ≤ N) (hq : q ≤ x (d.treeEdge v)) :
    ∃ i j : ℕ, i+j ≤ (d.backGroup v).card ∧
      (∑ e ∈ d.backGroup v, max 0 ((1+2*μ)*z e-μ)) ≤
        (1+2*μ)*min A (min (i*N) (1-q) + min (j*N) 1) - (i+j:ℕ)*μ := by
  let B := d.backGroup v
  let e := d.treeEdge v
  let U := G.cut {d.tree.parent v}
  have hg : insert e B ⊆ U := by
    rw [← d.group_eq_insert_backGroup]
    exact group_subset_center_cut d hs v
  have hU : e ∈ U := hg (mem_insert_self _ _)
  have hBU : B ⊆ U := fun _ ha => hg (mem_insert_of_mem ha)
  have hparts : ∃ F : Finset E, e ∈ F ∧ edgeSum z F ≤ 1 ∧ edgeSum z (U \ F) ≤ 1 := by
    obtain ⟨F,hF,h1,h2⟩ := hp
    by_cases he : e ∈ F
    · exact ⟨F,he,h1,h2⟩
    refine ⟨U \ F,mem_sdiff.mpr ⟨hU,he⟩,h2,?_⟩
    have hsub : U \ (U \ F) ⊆ F := by
      intro a ha
      exact by_contra fun h => (mem_sdiff.mp ha).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,h⟩)
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hz a)).trans h1
  obtain ⟨F,he,h1,h2⟩ := hparts
  let f := fun a => (1+2*μ)*z a-μ
  let S := B.filter (fun a => 0 < f a)
  let L := S ∩ F
  let R := S \ L
  have hsB : S ⊆ B := filter_subset _ _
  have hl : L ⊆ S := inter_subset_left
  have hr : R ⊆ S := sdiff_subset
  have hsum : edgeSum z L + edgeSum z R = edgeSum z S :=
    (add_comm _ _).trans (sum_sdiff hl)
  have hcard : L.card + R.card = S.card :=
    (add_comm _ _).trans (card_sdiff_add_card_eq_card hl)
  have hu (P : Finset E) (hP : P ⊆ S) : edgeSum z P ≤ P.card*N := by
    simpa only [edgeSum,sum_const,nsmul_eq_mul] using
      sum_le_sum (s:=P) (fun a ha => hN a (hsB (hP ha)))
  have hL : edgeSum z L ≤ 1-q := by
    have hsub : insert e L ⊆ F := insert_subset he inter_subset_right
    have hb : e ∉ B := by simp [e,B,DFSData.backGroup]
    have hh := (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hz a)).trans h1
    rw [sum_insert (show e ∉ L from fun h => hb (hsB (hl h)))] at hh
    have ht : q ≤ z e := by unfold e; rw [htree]; exact hq
    unfold edgeSum
    linarith only [hh,ht]
  have hR : edgeSum z R ≤ 1 := by
    have hsub : R ⊆ U \ F := fun a ha => mem_sdiff.mpr
      ⟨hBU (hsB (hr ha)),fun h => (mem_sdiff.mp ha).2 (mem_inter.mpr ⟨hr ha,h⟩)⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hz a)).trans h2
  have hmass := le_min ((sum_le_sum_of_subset_of_nonneg hsB (fun a _ _ => hz a)).trans hA)
    (hsum ▸ add_le_add (le_min (hu L hl) hL) (le_min (hu R hr) hR) :
      edgeSum z S ≤ min (L.card*N) (1-q) + min (R.card*N) 1)
  refine ⟨L.card,R.card,hcard.le.trans (card_le_card hsB),?_⟩
  have hid : (∑ a ∈ B, max 0 (f a)) = ∑ a ∈ S, f a := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro a _
    split
    · exact max_eq_right (by assumption : 0 < f a).le
    · exact max_eq_left (by linarith)
  rw [hid,hcard]
  unfold f
  rw [sum_sub_distrib, ← mul_sum,sum_const,nsmul_eq_mul]
  exact sub_le_sub (mul_le_mul_of_nonneg_left hmass (by linarith)) le_rfl
end TSP.Charged

namespace TSP.Charged
open Graph Chapter05 Chapter06 Chapter10 Improvements20261105 ScoredParameters Finset Classical
variable {E : Type}

noncomputable def mixedBound (A : Finset E) (z : E → ℝ) : ℝ :=
  max (24 * min ((A.card : ℝ)-1) (∑ i ∈ A, incidenceRamp (1/2) (z i)))
    ((360/19)*min ((A.card : ℝ)-1) ((∑ i ∈ A, incidenceRamp (9/20) (z i))-(1-2*(9/20))) +
     (96/19)*min ((A.card : ℝ)-1) (massSlope*(∑ i ∈ A, z i)-1))

noncomputable def rawBound (A : Finset E) (z : E → ℝ) (q o M : ℝ) : ℝ :=
  (360/19)*((∑ i ∈ A, incidenceRamp (9/20) (z i))-(1-2*(9/20))) +
    (96/19)*(∑ i ∈ A, perBackPayment A.card (benchmark A.card M q o) (z i)) - 96/19

def rowPart (A : Finset E) (z : E → ℝ) (q M b : ℝ) : Prop :=
  0 ≤ b ∧ (b < 1 → 1 < ∑ i ∈ A, z i →
    (∀ k : ℕ, A.card = 2*k → q + (∑ i ∈ A, z i) ≤ 1 + k*M) ∧
    ∀ μ : ℝ, 0 ≤ μ → ∃ i j : ℕ, i+j ≤ A.card ∧
      (∑ e ∈ A, max 0 ((1+2*μ)*z e-μ)) ≤
        (1+2*μ)*min (∑ e ∈ A, z e) (min (i*M) (1-q) + min (j*M) 1) - (i+j:ℕ)*μ)

def sourceRule (A : Finset E) (z : E → ℝ) (q o M g I : ℝ) (i j : ℤ) : Prop :=
  (M = q ∧ (A.card ≤ 25 → q ≤ lower A.card ∨ upper A.card ≤ q ∨ incomingThreshold A.card ≤ g)
    ∧ I ≤ mixedBound A z) ∨
  (4 ≤ A.card ∧ A.card ≤ 25 ∧ lower A.card ≤ M ∧ M ≤ upper A.card ∧
    M ≤ benchmark A.card M q o ∧
    (i=1 → j=1 → I ≤ rawBound A z q o M) ∧
    I ≤ max (rawBound A z q o M) (-(20720/519)*(2-(∑ e ∈ A, z e))))

def targetRule (r : ℕ) (q y u N : ℝ) : Prop :=
  N = y ∨ (Gate r q N ∧ N ≤ benchmark r N y u)

noncomputable def forceLoss (y : ℝ) := max (24 * min y (1-y) - 4) 0
noncomputable def savingTerm (q o e y a loss : ℝ) :=
  if (13/40 : ℝ) ≤ y then max 0 (max
    ((704/5)*(q+o)-(415/2)*(a-1)-forceLoss y-loss)
    ((704/5)*e-((415/2)-(704/5))*(q+o)-(415/2)*(a-1)-forceLoss y-(704/5)*o-loss))
  else 0

noncomputable def rowTarget (q o e y u a I : ℝ) (j : ℤ) (r : ℕ) :=
  if j = 0 ∨ r = 1 then (0 : ℝ) else min 56 (24*(a-1)+I -
    (if 1 < a then
     24*max (min (min y (1-y)) (a/2)) (min (a/2) u) + savingTerm q o e y a 0
     else savingTerm q o e y a (48*y)))

/-- A statement only about bounded real numbers and finite sums. -/
def Arithmetic (δ : ℝ) : Prop :=
  ∀ (E : Type) (A B : Finset E) (z : E → ℝ)
    (q o e y u M N I J b c : ℝ) (i j : ℤ),
    6 ≤ A.card → 1 ≤ B.card → (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
    0 ≤ q → 0 ≤ o → 0 ≤ y → 0 ≤ u → e ≤ 1-q →
    0 < (415/2)*(e-o)-704/5 →
    q ≤ M → M ≤ 1 → y ≤ N → N ≤ 1 →
    (∀ f ∈ A, 0 ≤ z f ∧ z f ≤ M) → (∀ f ∈ B, 0 ≤ z f ∧ z f ≤ N) →
    (∑ f ∈ A, z f) - 1 = e → q+o+y+(∑ f ∈ B, z f) = 2 →
    rowPart A z q M b → rowPart B z y N c →
    sourceRule A z q o M (1-q-e) I i j → targetRule B.card q y u N → J ≤ mixedBound B z →
    (1+41/519)*((415/2)*(e-o)-704/5) + 24*(1-q-e) +
      (if i=0 then 60*(1-q-e) else min 56 (24*((∑ f ∈ A, z f)-1)+I)) +
      rowTarget q o e y u (∑ f ∈ B, z f) J j B.card ≤
    (4+δ)*((A.card:ℝ)+B.card) + 2*(b+c) +
      (162/19)*((if i=1 ∧ j=1 ∧ 3 ≤ A.card ∧ 3 ≤ B.card then 1 else 0 : ℕ) : ℝ)
end TSP.Charged
