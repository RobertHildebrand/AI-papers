import RegionCount
open Finset
open scoped Classical
noncomputable section
namespace Grid
set_option maxHeartbeats 1000000
variable {I : Type} [Fintype I] [DecidableEq I]

theorem fixed_matrix (K : ℕ) (hK : 0 < K) (m : Option I → ℕ) (o : Option I)
    (hp : ∀ i ∈ sl o, 0 < m i) (H : ℕ) (q : I → ℕ)
    (hh : H = K*m none + 1) (hs : ∀ i, q i = K*m (some i) + 1)
    (hm : ∀ i, q i ≤ H) (l : Option I → List ℕ)
    (hl : ∀ i, (l i).sum = m i ∧ (0 < m i → 1 ∈ l i) ∧ Full K (l i)) :
    ∃ (s : Finset I) (P : Finset (Col l → ℝ)),
      (∀ t, cost q H s ≤ cost q H t) ∧ P.Nonempty ∧ P ⊆ rect (fun _ => K+1) ∧
      Profile (mat l) o m ∧ (∀ j k, 0 ≤ mat l j k) ∧
      ∀ pos : Bool, cost q H s ≤ constD (Fintype.card I)*2^(Fintype.card I+1) *
        ((critical P (mat l) (chart o pos)).ncard:ℝ) := by
  have hH : 1 ≤ H := by omega
  obtain ⟨s,A,G,L,v,hmin,hc,hb,hd,hsep⟩ := lift K hK m o H q hh hs hH hm
  have hq : ∀ i, 0 < q i := fun i => by rw [hs]; omega
  have hv : 0 < cost q H s := by
    have hprod (r : Finset I) : 0 < ∏ i ∈ r, (q i:ℝ) :=
      prod_pos (fun i _ => Nat.cast_pos.mpr (hq i))
    have hp1 := hprod s
    have hp2 := hprod univ
    unfold cost volume scale
    positivity
  have hg : 0 < G.card := by
    by_contra! hz
    rw [show G.card = 0 by omega,Nat.cast_zero,mul_zero] at hc
    exact hv.not_ge hc
  obtain ⟨x,hx⟩ := card_pos.mp hg
  have hd' (y : ↥A) (j) : Digit K (l j) (v y j) := by
    apply (hl j).2.2
    rw [(hl j).1]
    exact (digit_range (hb j) _).mp (digits (hd y j))
  choose u hu he using fun (y : ↥A) j => digits (hd' y j)
  let f : ↥A → Col l → ℕ := fun y k => u y k.1 k.2
  let g := fun y => emb (f y)
  have heval (t) (y : ↥A) : evalObj (mat l) t (g y) = value t (v y) := by
    simp only [evalObj,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,value]
    apply sum_congr rfl
    intro i _
    rw [show g y = emb (f y) from rfl,mat_score]
    exact congrArg (fun a : ℕ => t i * (a:ℝ)) (he y i)
  refine ⟨s,univ.image g,hmin,⟨g x,mem_image_of_mem _ (mem_univ _)⟩,?_,
    block_profile o (fun i => ⟨(hl i).1,(hl i).2.1⟩) hp,?_,?_⟩
  · intro z hz
    obtain ⟨y,_,rfl⟩ := mem_image.mp hz
    exact (mem_rect _).mpr ⟨f y,fun k => Nat.lt_succ_of_le (hu y k.1 k.2),rfl⟩
  · intro j k; unfold mat; split <;> simp
  · intro pos
    refine hc.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (strict_count g ⟨x⟩ (mat l) o pos G ?_)) (by positivity))
    intro y hy
    obtain ⟨t,ht,hp',hs'⟩ := hsep y hy
    refine ⟨t,ht,hp',?_⟩
    intro z hz
    rw [heval,heval]
    exact hs' z hz
end Grid
