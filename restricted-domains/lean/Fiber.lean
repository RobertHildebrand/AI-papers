import RegionCount
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {N J L : Type} [Fintype N] [Fintype J] [Fintype L]
variable {A : Finset (N → ℝ)} {c : J → N → ℤ} {D : Set (J → ℝ)}

theorem common_opt {F G} (hF : F ∈ critical A c D) (hG : G ∈ critical A c D)
    {x} (hx : x ∈ F) (hy : x ∈ G) : F = G := by
  have sub {S T} (hS : S ∈ critical A c D) (hT : T ∈ critical A c D)
      (hs : x ∈ S) (ht : x ∈ T) : S ⊆ T := by
    obtain ⟨t,ht',e⟩ := hT.2
    have hd := (intrinsicInterior_subset ht').1
    have hx' : x ∈ optimal A c t := e.symm ▸ ht
    intro y hy'
    have hmem : y ∈ hull A := by
      obtain ⟨s,_,es⟩ := hS.2
      rw [← es] at hy'
      exact hy'.1
    rw [← e]
    exact ⟨hmem,fun z hz => (hx'.2 z hz).trans_eq (crit_tie hS hs hy' hd)⟩
  exact Set.Subset.antisymm (sub hF hG hx hy) (sub hG hF hy hx)

theorem critical_rep (hn : A.Nonempty) {F} (hF : F ∈ critical A c D) :
    ∃ t ∈ D, optimal A c t = F ∧ ∃ x ∈ A, x ∈ F := by
  obtain ⟨t,ht,e⟩ := hF.2
  obtain ⟨x,hx,hm⟩ := max_vertex A hn (∑ j, t j • vec (c j))
  have ha := (mem_filter.mp hx).1
  refine ⟨t,(intrinsicInterior_subset ht).1,e,x,ha,?_⟩
  rw [← e]
  refine ⟨gen_mem ha,(opt_hull _ _ _ ?_).1⟩
  intro y hy
  rw [dot_sum,dot_sum]
  exact hm _ hy

def enc (p : L → ℝ) (j : L) (b : Bool) := (b,fun i : ↥(sl j) => p i)

theorem fiber_bound (hn : A.Nonempty) (p : (N → ℝ) → L → ℝ) (j : L) (B : Finset Bool)
    (S : Finset (↥(sl j) → ℝ)) (hs : ∀ x ∈ A, (fun i : ↥(sl j) => p x i) ∈ S)
    (h : ∀ t ∈ D, ∃ a b, (decide (0 ≤ a j)) ∈ B ∧
      ∀ x ∈ A, evalObj c t x = form a (p x) + b) :
    (criticalRegions A c D).ncard ≤ B.card * S.card := by
  rw [regions_equal,← card_product,← Set.ncard_coe_finset]
  let R := critical A c D
  choose! t ht he x hx hf using fun F (hF : F ∈ R) => critical_rep hn hF
  choose! a b hb hv using fun F (hF : F ∈ R) => h (t F) (ht F hF)
  let g := fun F => enc (p (x F)) j (decide (0 ≤ a F j))
  have hm : Set.MapsTo g R (↑(B ×ˢ S) : Set _) := fun F hF =>
    mem_product.mpr ⟨hb F hF,hs _ (hx F hF)⟩
  apply Set.ncard_le_ncard_of_injOn g hm _ (B ×ˢ S).finite_toSet
  have step (F G) (hF : F ∈ R) (hG : G ∈ R) (e : g F = g G)
      (w : a F j * p (x F) j ≤ a F j * p (x G) j) : F = G := by
    apply common_opt hF hG _ (hf G hG)
    rw [← he F hF]
    have hopt : x F ∈ optimal A c (t F) := by rw [he F hF]; exact hf F hF
    refine ⟨gen_mem (hx G hG),fun y hy => (hopt.2 y hy).trans ?_⟩
    rw [hv F hF _ (hx F hF),hv F hF _ (hx G hG)]
    apply add_le_add_left
    change (∑ i, a F i * p (x F) i) ≤ ∑ i, a F i * p (x G) i
    apply sum_le_sum
    intro i hi
    by_cases ij : i = j
    · subst i; exact w
    have eq : p (x F) i = p (x G) i := congrFun (congrArg Prod.snd e)
      (⟨i,mem_erase.mpr ⟨ij,hi⟩⟩ : ↥(sl j))
    rw [eq]
  intro F hF G hG e
  have same : 0 ≤ a F j ↔ 0 ≤ a G j := by
    have eq : decide (0 ≤ a F j) = decide (0 ≤ a G j) := congrArg Prod.fst e
    simpa using eq
  by_cases pos : 0 ≤ a F j
  · rcases le_total (p (x F) j) (p (x G) j) with h1|h1
    · exact step F G hF hG e (mul_le_mul_of_nonneg_left h1 pos)
    exact (step G F hG hF e.symm (mul_le_mul_of_nonneg_left h1 (same.mp pos))).symm
  rcases le_total (p (x F) j) (p (x G) j) with h1|h1
  · exact (step G F hG hF e.symm (mul_le_mul_of_nonpos_left h1
      (le_of_not_ge (mt same.mpr pos)))).symm
  exact step F G hF hG e (mul_le_mul_of_nonpos_left h1 (le_of_not_ge pos))
end Grid
