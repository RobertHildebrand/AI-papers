import ELower
import EBox
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 2000000
variable {I : Type} [Fintype I] [DecidableEq I]

def broad (U : Set (Option I → ℝ)) (W : I → ℕ) (N F : ℕ) :=
  ∃ v : I → ℝ, (∀ i, |v i| ≤ (F:ℝ) * (N/W i:ℝ)) ∧
    ∀ t : Option I → ℝ, t none = 1 →
      (∀ i, |t (some i) - v i| ≤ 2*((N:ℝ)/W i)/F) → t ∈ closure (rays U)

def divisor (m F : ℕ) : ℝ := 16*baseC m + F + 4*(m:ℝ)*((F:ℝ)^2+1)
def broadLoss (m F : ℕ) := 4*(divisor m F)^m*baseC m*3^m*2^(m+1)

theorem broad_lower (b W : I → ℕ) (N F : ℕ) (hn : 8 ≤ N) (hf : 0 < F)
    (hb : ∀ i, 0 < b i) (hw : ∀ i, b i ≤ W i ∧ W i ≤ N)
    (U : Set (Option I → ℝ)) (h : broad U W N F)
    (s : Finset I) (ht : 0 < scale (effective b (fun i => padlen (W i) (b i))) N s)
    (mx : ∀ t, scale (effective b (fun i => padlen (W i) (b i))) N t ≤
      scale (effective b (fun i => padlen (W i) (b i))) N s) :
    price b (fun i => padlen (W i) (b i)) N s ≤
      broadLoss (Fintype.card I) F * cap U (rect (sides b N)) := by
  obtain ⟨v,hv,box⟩ := h
  let l := fun i => padlen (W i) (b i)
  let k := fun i => ⌊(F:ℝ)*v i⌋
  let m := Fintype.card I
  let C := baseC m
  let D := divisor m F
  let K := (F:ℝ)^2+1
  have cp : 0 < C := by unfold C baseC;positivity
  have fp : (0:ℝ) < F := by positivity
  have dp : D = 16*C+F+4*(m:ℝ)*K := rfl
  have kp : 0 < K := by unfold K;positivity
  have dc : 16*C ≤ D := by rw [dp];linarith [show 0 ≤ 4*(m:ℝ)*K by positivity]
  have fd : (F:ℝ) < D := by rw [dp];linarith [show 0 ≤ 4*(m:ℝ)*K by positivity]
  have dk : 4*(m:ℝ)*K ≤ D := by rw [dp];linarith
  have wp (i) : (0:ℝ) < W i := by exact_mod_cast (hb i).trans_le (hw i).1
  have wn (i) : (W i:ℝ) ≤ N := by exact_mod_cast (hw i).2
  have ek (i) : |(k i:ℝ) - F*v i| ≤ 1 :=
    abs_le.mpr ⟨by unfold k;linarith [Int.lt_floor_add_one ((F:ℝ)*v i)],
      by unfold k;linarith [Int.floor_le ((F:ℝ)*v i)]⟩
  have bud (i) : |(k i:ℝ)| * b i ≤ K*N := by
    have a := abs_sub_abs_le_abs_sub (k i:ℝ) (F*v i)
    rw [abs_mul,abs_of_pos fp] at a
    have b1 := mul_le_mul_of_nonneg_left (hv i) fp.le
    have b2 : 1 ≤ (N:ℝ)/W i := (one_le_div (wp i)).mpr (wn i)
    have h1 : |(k i:ℝ)| ≤ K*((N:ℝ)/W i) := by unfold K;nlinarith only [a,b1,b2,ek i]
    rw [← mul_div_assoc,le_div_iff₀ (wp i)] at h1
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast (hw i).1 : (b i:ℝ) ≤ W i) (abs_nonneg _)).trans h1
  have facts (i) := pad_facts (H:=W i) (hb i)
  have low (i) : b i ≤ effective b l i := Nat.le_mul_of_pos_right _ (facts i).1
  have high (i) : effective b l i ≤ N := by
    by_cases hi : 1 < l i
    · exact (Nat.mul_le_mul_left (b i) (show l i ≤ l i ^ 2 by nlinarith)).trans
        (((facts i).2.1 hi).trans (hw i).2)
    have he : l i = 1 := le_antisymm (by omega) (facts i).1
    simpa [effective,he] using (hw i).1.trans (hw i).2
  have cone (t : Option I → ℝ) (et : t none = 1)
      (hs : ∀ i, |(F:ℝ)*t (some i)-k i| ≤ (N:ℝ)/W i) : t ∈ closure (rays U) := by
    apply box t et
    intro i
    rw [le_div_iff₀ fp,mul_comm,← abs_of_pos fp,← abs_mul,mul_sub]
    exact (abs_sub_le _ (k i:ℝ) _).trans (by linarith [hs i,ek i,(one_le_div (wp i)).mpr (wn i)])
  have H := many_lower b l N F hn hf k (fun i => W i) K D C rfl dc fd dk hb bud
    (fun i => ⟨wp i,wn i⟩) low high
    (fun i => by change (W i:ℝ)*b i ≤ 4*((b i*l i:ℕ):ℝ)^2;exact_mod_cast (facts i).2.2)
    U cone s ht mx
  have ep : ∀ i, 0 < sides b N i := by intro i;cases i;exact (by change 0 < N;omega);exact hb _
  have eq : ∀ i, sides b (2*N) i ≤ 2*sides b N i := by intro i;cases i <;> simp [sides];omega
  have a := Nat.cast_le (α:=ℝ) |>.mpr (enlarge U _ _ 2 ep eq)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Fintype.card_option] at a
  have d0 : 0 < D := by linarith
  apply H.trans
  apply (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 4*D^m*C*3^m)).trans
  change _ ≤ 4*D^m*C*3^m*2^(m+1)*_
  exact le_of_eq (by unfold m;ring)
end Sector
