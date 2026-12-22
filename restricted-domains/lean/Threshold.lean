import FullProduct
import Free
import FiniteMax
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1000000

theorem capacity_realized (K : ℕ) (hk : 0 < K) (m : Option I → ℕ)
    (hp : ∀ i, 0 < m (some i)) (h : threshold K m ≤ K*m none) :
    ∃ (l : Option I → List ℕ) (P : Finset (Col l → ℝ)),
      P.Nonempty ∧ P ⊆ rect (fun _ => K+1) ∧ Profile (mat l) none m ∧
      (∀ j k, 0 ≤ mat l j k) ∧ Fintype.card (Col l) = ∑ i, width K (m i) ∧
      (criticalRegions P (mat l) (chart none false)).ncard = capacity K m := by
  let L := lengths K m
  let q := fun i => L i + 1
  obtain ⟨z,hz⟩ := roof_exists L (K*m none) h
  let co := fun x : Pts q => fun i => (x i).val
  have hin (x) : Inside L (co x) := fun i => Nat.lt_succ_iff.mp (x i).isLt
  let v := fun x : Pts q => fun j : Option I => Option.elim j (z (co x)) (co x)
  have hv (x) (j : Option I) : v x j ≤ K*m j := by
    cases j with
    | none => exact (hz _ (hin x)).1
    | some i => exact hin x i
  choose l hb using fun i => make_block hk (m i)
  choose u hu he using fun (x : Pts q) j => (digit_range (hb j) _).mpr (hv x j)
  let f : Pts q → Col l → ℕ := fun x k => u x k.1 k.2
  let g := fun x => emb (f x)
  have heval (t) (y : Pts q) : evalObj (mat l) t (g y) = value t (v y) := by
    simp only [evalObj,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,value]
    apply sum_congr rfl
    intro i _
    rw [show g y = emb (f y) from rfl,mat_score]
    exact congrArg (fun a : ℕ => t i * (a:ℝ)) (he y i)
  have ne : Nonempty (Pts q) := ⟨fun i => ⟨0,Nat.succ_pos _⟩⟩
  let P := univ.image g
  have hn : P.Nonempty := univ_nonempty.image _
  have sub : P ⊆ rect (fun _ => K+1) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact (mem_rect _).mpr ⟨f x,fun k => Nat.lt_succ_of_le (hu x k.1 k.2),rfl⟩
  have prof : Profile (mat l) none m := by
    apply block_profile none (fun i => ⟨(hb i).1,(hb i).2.1⟩)
    intro i hi
    cases i with
    | none => simp [sl] at hi
    | some i => exact hp i
  refine ⟨l,P,hn,sub,prof,?_,?_,le_antisymm
    (capacity_upper hn sub prof (fun _ ht => ht.1)) ?_⟩
  · intro j k; unfold mat; split <;> simp
  · rw [Fintype.card_sigma]
    exact sum_congr rfl fun i _ => (Fintype.card_fin _).trans (hb i).2.2.2.2
  have hc : capacity K m = (univ : Finset (Pts q)).card := by
    simp [capacity,Pts,q,L,lengths,Fintype.card_pi]
  rw [regions_equal,hc]
  apply free_count g ne
  intro x _
  obtain ⟨a,ha⟩ := (hz _ (hin x)).2
  let t : Option I → ℝ := fun j => Option.elim j 1 a
  have e (y) : evalObj (mat l) t (g y) = (z (co y):ℝ) + value a (co y) := by
    rw [heval,value,Fintype.sum_option]
    change 1 * (z (co y):ℝ) + value a (co y) = _
    rw [one_mul]
  refine ⟨t,rfl,?_⟩
  intro y hy
  rw [e,e]
  exact ha (co y) (hin y) (fun he' => hy (funext fun i => Fin.ext (congrFun he' i)))

theorem exact_threshold (K : ℕ) (hk : 0 < K) (m : Option I → ℕ)
    (hp : ∀ i, 0 < m (some i)) :
    attainable K m none (capacity K m) ↔ threshold K m ≤ K*m none := by
  constructor
  · rintro ⟨N,fi,A,c,D,hn,sub,prof,_,_,hd,he⟩
    exact capacity_necessary hn sub prof hd he.ge
  intro h
  obtain ⟨l,P,hn,sub,prof,_,_,he⟩ := capacity_realized K hk m hp h
  refine ⟨Col l,inferInstance,P,mat l,chart none false,hn,sub,prof,
    ⟨fun _ => 1,rfl,by simp⟩,?_,fun _ ht => ht.1,he⟩
  intro x hx y hy a b _ _ e
  exact ⟨by simp [hx.1,hy.1,e],by simp⟩
end Grid
