import EMap
import ENormal
import EClip
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 2000000
variable {J I : Type} [Fintype J] [Fintype I]

def transferData (D : Set (J → ℝ)) (U : Set (I → ℝ)) (q : J → ℕ) (p : I → ℕ) (K : ℕ) :=
  ∃ A : I → J → ℤ, (∀ i j, |A i j| ≤ (K:ℤ) ∧ (A i j ≠ 0 → q j ≤ p i)) ∧
    ∀ t ∈ intrinsicInterior ℝ D, ∃ r ∈ intrinsicInterior ℝ U,
      ∃ a : ℝ, 0 < a ∧ pullDir A r = a • t

def mapCost (J I : Type) [Fintype J] [Fintype I] (K : ℕ) :=
  (2*Fintype.card J*K+1)^Fintype.card I

theorem transfer_bound {D : Set (J → ℝ)} {U : Set (I → ℝ)} {q : J → ℕ} {p : I → ℕ}
    {K : ℕ} (h : transferData D U q p K) (hp : ∀ i, 0 < p i) :
    cap D (rect q) ≤ cap U (rect p) * mapCost J I K := by
  obtain ⟨A,hA,dual⟩ := h
  exact matrix_transfer A p q K hp hA D U dual

def cutData (V : Set (I → ℝ)) (p c : I → ℕ) (K : ℕ) :=
  (∀ i, c i ≤ p i) ∧ (p = c ∨ ∃ j,
    (∀ t ∈ intrinsicInterior ℝ V, 0 < t j ∧ ∀ i, 0 ≤ t i ∧ t i ≤ (K:ℝ)*t j) ∧
    ∀ i, i ≠ j → p i = c i ∧ p i ≤ c j)

theorem cut_bound {V : Set (I → ℝ)} {p c : I → ℕ} {K : ℕ}
    (cut : cutData V p c K) (hc : ∀ i, 0 < c i) :
    cap V (rect c) ≤ cap V (rect p) ∧
    cap V (rect p) ≤ cap V (rect c) * (Fintype.card I * K + 1) := by
  constructor
  · apply cap_mono
    intro x hx
    obtain ⟨u,hu,rfl⟩ := (mem_rect _).mp hx
    exact (mem_rect _).mpr ⟨u,fun i => (hu i).trans_le (cut.1 i),rfl⟩
  rcases cut.2 with eq|⟨j,h,g⟩
  · rw [eq];exact Nat.le_mul_of_pos_right _ (by omega)
  exact clip_general V K j p c (c j) (hc j) rfl h g

variable {P : Type} [Fintype P]
def bridgeData (D : Set (J → ℝ)) (U : Set (P → ℝ)) (q : J → ℕ) (b : P → ℕ)
    (V : Set (I → ℝ)) (p c : I → ℕ) (K : ℕ) :=
  (∀ i, 0 < c i) ∧ transferData D V q p K ∧ transferData V D p q K ∧ cutData V p c K ∧
    transferData V U c b K ∧ transferData U V b c K

theorem bridge_bounds {D : Set (J → ℝ)} {U : Set (P → ℝ)} {q : J → ℕ} {b : P → ℕ}
    {V : Set (I → ℝ)} {p c : I → ℕ} {K : ℕ}
    (h : bridgeData D U q b V p c K) (hq : ∀ j, 0 < q j) (hb : ∀ i, 0 < b i) :
    cap U (rect b) ≤ cap D (rect q) * (mapCost I J K * mapCost P I K) ∧
    cap D (rect q) ≤ cap U (rect b) *
      (mapCost I P K * (Fintype.card I*K+1) * mapCost J I K) := by
  obtain ⟨hc,a,a',cut,e,e'⟩ := h
  obtain ⟨lo,hi⟩ := cut_bound cut hc
  have hp (i) := (hc i).trans_le (cut.1 i)
  constructor
  · rw [← mul_assoc]
    exact (transfer_bound e' hc).trans (Nat.mul_le_mul_right _ (lo.trans (transfer_bound a' hq)))
  rw [← mul_assoc,← mul_assoc]
  exact (transfer_bound a hp).trans (Nat.mul_le_mul_right _
    (hi.trans (Nat.mul_le_mul_right _ (transfer_bound e hb))))
end Sector
