import IntegerReal
import AllSlots
import Mathlib.Data.Finset.Max
noncomputable section
open ContinuousLot Finset
namespace FloorReal
variable {m N U n : ℕ} {p t y B : ℝ}
def valid (m : ℕ) (p t : ℝ) (U N : ℕ) (B : ℝ) :=
  ∃ k ≤ N, ∃ y l, 0 ≤ y ∧ Path m p t y true k l ∧ l.sum = U ∧ k*t+y ≤ B

theorem sound {l : List ℝ} (hy : 0 ≤ y) (h : Path m p t y true n l) :
    Fits m n p t y l.sum := by
  have aux : ∃ f : ℕ → List ℝ, f 0 = List.replicate m 0 ∧ f n = l ∧
      ∀ j < n, Step (f j) (f (j+1)) ((y+(f j).sum+j*t)/p) := by
    induction h with
    | start => exact ⟨fun _ => List.replicate m 0,rfl,rfl,by simp⟩
    | @more j l r x z rest _ pick put _ inc _ bound ih =>
      obtain ⟨f,e,hf,steps⟩ := ih
      refine ⟨fun i => if i ≤ j then f i else r, by simp [e],by simp,?_⟩
      intro i hi
      by_cases h : i < j
      · simpa [h.le,show i+1 ≤ j by omega] using steps i h
      have he : i = j := by omega
      subst i
      simp only [le_refl,ite_true,Nat.not_succ_le_self,ite_false,hf]
      exact ⟨x,z,rest,pick,put,inc,bound⟩
  obtain ⟨f,e,hf,steps⟩ := aux
  exact ⟨hy,f,e,congrArg List.sum hf,steps⟩

theorem extend (hp : 0 < p) {i j : ℕ} (hi : (U:ℝ) ≤ G m p t (B-i*t) i)
    (le : i ≤ j) : (U:ℝ) ≤ G m p t (B-j*t) j := by
  induction j,le using Nat.le_induction with
  | base => exact hi
  | succ j _ ih =>
    have h := shift m p t hp (B-(j+1:ℕ)*t) j
    rw [show B-(j+1:ℕ)*t+t = B-j*t by push_cast; ring] at h
    exact le_trans ih h

theorem produce (hm : 0 < m) (hp : 0 < p) (ht : 0 < t) (hy : 0 ≤ y)
    (le : n ≤ N) (h : (U:ℝ) ≤ G m p t y n) : valid m p t U N (n*t+y) := by
  obtain ⟨j,hj,r,a,eq⟩ := attain hm hp ht.le hy h
  obtain ⟨k,v,u,hk,hv,e,pr,path⟩ := compress hp ht.le a
  refine ⟨k,by omega,v,u,le_trans hy hv,path,pr.sum_eq.symm.trans eq,?_⟩
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hj) ht.le]

theorem deadline (hm : 0 < m) (hp : 0 < p) (ht : 0 < t) (hb : 0 ≤ B) :
    let K := min N ⌊B/t⌋₊
    valid m p t U N B ↔ (U:ℝ) ≤ G m p t (B-K*t) K := by
  intro K
  constructor
  · rintro ⟨i,hi,v,l,hv,path,eq,h⟩
    have le : i ≤ K := le_min hi (Nat.le_floor ((le_div_iff₀ ht).mpr (by linarith)))
    refine extend hp ?_ le
    rw [← eq]
    exact le_trans (upper hp ht.le path) (monoY m p t hp (by linarith : v ≤ B-i*t) i)
  · intro h
    have hk : (K:ℝ) ≤ B/t := le_trans (Nat.cast_le.mpr (min_le_right _ _))
      (Nat.floor_le (div_nonneg hb ht.le))
    have e := produce hm hp ht (sub_nonneg.mpr ((le_div_iff₀ ht).mp hk)) (min_le_left _ _) h
    rwa [add_sub_cancel] at e

theorem minimum (hm : 0 < m) (hp : 0 < p) (ht : 0 < t) (hu : 0 < U) (hN : 0 < N) :
    ∃ k, 0 < k ∧ k ≤ N ∧ IsLeast {B | valid m p t U N B} (F m p t U k) := by
  obtain ⟨k,hk,best⟩ := exists_min_image (Icc 1 N) (F m p t U) ⟨1,mem_Icc.mpr ⟨le_rfl,hN⟩⟩
  obtain ⟨a,b⟩ := mem_Icc.mp hk
  have e := (least (U := U) hm hp ht.le a).1
  refine ⟨k,a,b,produce hm hp ht e.1 b e.2,?_⟩
  rintro B ⟨j,hj,z,l,hz,path,h,le⟩
  have g := upper hp ht.le path
  rw [h] at g
  have pos : 1 ≤ j := by
    by_cases he : j = 0
    · rw [he,zero] at g; have u : (0:ℝ) < U := by exact_mod_cast hu
      linarith
    · omega
  have a' := (least (U := U) hm hp ht.le pos).2 (show z ∈ A m p t U j from ⟨hz,g⟩)
  refine le_trans (best j (mem_Icc.mpr ⟨pos,hj⟩)) ?_
  unfold F; linarith

theorem strictGap (s : Stream) (ht : 0 < t) (hu : 0 < U) (hN : 0 < N) :
    ∃ k j, 0 < k ∧ k ≤ N ∧ 0 < j ∧ j ≤ N ∧
      IsLeast {B | valid s.m s.p t U N B} (F s.m s.p t U j) ∧
      Fits s.m k s.p t (tail s U t k) U ∧
      (∀ i, 0 < i → i ≤ N → ∀ y, Fits s.m i s.p t y U → cost t (tail s U t) k ≤ i*t+y) ∧
      cost t (tail s U t) k ≤ F s.m s.p t U j ∧
      F s.m s.p t U j < cost t (tail s U t) k + s.p := by
  obtain ⟨k,hk,le,fit,best⟩ := optimum s (Nat.cast_nonneg U) ht hN
  obtain ⟨j,hj,b,mn⟩ := minimum s.hm s.hp ht hu hN
  refine ⟨k,j,hk,le,hj,b,mn,fit,best,?_,?_⟩
  · obtain ⟨i,hi,y,l,hy,path,eq,bd⟩ := mn.1
    have r := sound hy path
    rw [eq] at r
    have g := upper s.hp ht.le path
    rw [eq] at g
    have pos : 0 < i := by
      by_cases he : i = 0
      · rw [he,zero] at g; have u : (0:ℝ) < U := by exact_mod_cast hu
        linarith
      · omega
    exact le_trans (best i pos hi y r) bd
  · obtain ⟨z,hz,lt,e⟩ := strictRound s ht.le fit.1 k
    rw [reaches s _ _ hk] at e
    have g := mn.2 (produce s.hm s.hp ht hz le e)
    unfold cost; linarith
#print axioms deadline
#print axioms strictGap
end FloorReal
