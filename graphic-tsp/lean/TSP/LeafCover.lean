import TSP.Improvements20261105.FullFloorTightness
import TSP.Chapter05.DFSData

/- A leaf recurrence for the signed cover. No matching polytope or
   linear programming duality is required for these links. -/
namespace TSP.Improvements20261105
open Graph Chapter05 Classical Finset
variable {I : Type} [Fintype I] [DecidableEq I]

theorem leaf_cover (D : I → ℕ) (next : I → I) (links : Finset I)
    (hdepth : ∀ s ∈ links, D s < D (next s)) (hinj : Set.InjOn next (links : Set I))
    (floor ell : I → ℝ) :
    ∃ M : Finset I, ∃ z : I → ℝ,
      M ⊆ links ∧
      (∀ s ∈ M, ∀ t ∈ M, ∀ a,
        (a = s ∨ a = next s) → (a = t ∨ a = next t) → s = t) ∧
      (∀ s ∈ M, 0 < ell s - floor s - floor (next s)) ∧
      (∀ a, floor a ≤ z a) ∧
      (∀ s ∈ links, ell s ≤ z s + z (next s)) ∧
      (∑ a, z a) = (∑ a, floor a) + ∑ s ∈ M, (ell s - floor s - floor (next s)) := by
  induction links using Finset.strongInductionOn generalizing floor with
  | _ L ih =>
    by_cases hem : L.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hem]
      exact ⟨∅,floor,by simp⟩
    obtain ⟨s,hs,hm⟩ := L.exists_max_image D hem
    have hd := hdepth s hs
    have hn : s ≠ next s := fun h => (ne_of_lt hd) (congrArg D h)
    have hsub := erase_subset s L
    have hnext (i) (hi : i ∈ L.erase s) : next s ≠ i ∧ next s ≠ next i := by
      have h := mem_erase.mp hi
      exact ⟨fun h' => (not_lt.mpr (hm i h.2)) (h' ▸ hd),
        fun h' => h.1 (hinj h.2 hs h'.symm)⟩
    let k := max (ell s - floor s - floor (next s)) 0
    have hk := le_max_right (ell s - floor s - floor (next s)) 0
    let f := fun i => floor i + if i = s then k else 0
    have hf (i) : floor i ≤ f i := by unfold f; split <;> linarith [show 0 ≤ k from hk]
    obtain ⟨M,z,hM,hmatch,hpos,hfloor,hlink,hsum⟩ :=
      ih (L.erase s) (erase_ssubset hs) (fun i hi => hdepth i (hsub hi))
        (hinj.mono (show (↑(L.erase s) : Set I) ⊆ L from fun _ h => hsub h)) f
    have hmL := Subset.trans hM hsub
    have hloop (i) (hi : i ∈ M) : id i ≠ next i :=
      fun h => (ne_of_lt (hdepth i (hmL hi))) (congrArg D h)
    have hsat (i) (hi : i ∈ M) : 0 < ell i - floor i - floor (next i) := by
      linarith only [hf i,hf (next i),hpos i hi]
    have hz (i) := (hf i).trans (hfloor i)
    have hcost (i) (hi : i ∈ L) : ell i ≤ z i + z (next i) := by
      by_cases he : i = s
      · subst i
        have hl : floor s + k ≤ z s := by simpa [f] using hfloor s
        linarith only [hl,hz (next s),show ell s-floor s-floor (next s) ≤ k from le_max_left _ _]
      exact hlink i (mem_erase.mpr ⟨he,hi⟩)
    let A := matchingEndpoints id next M
    have hh := full_floor_cost_partition id next M hloop hmatch f z ell hsum
    have hid (g : I → ℝ) :
        (∑ i ∈ univ \ A, g i) + (∑ i ∈ M, ell i) =
        (∑ i, g i) + ∑ i ∈ M, (ell i - g i - g (next i)) := by
      have h := sum_sdiff (f:=g) (subset_univ (matchingEndpoints id next M))
      rw [matching_endpoint_sum id next M hloop hmatch,sum_add_distrib] at h
      simp only [id_eq] at h
      unfold A
      rw [sum_sub_distrib,sum_sub_distrib]
      linarith only [h]
    have hdiff : (∑ a, z a) = (∑ a, floor a) +
        (∑ i ∈ M, (ell i - floor i - floor (next i))) + if s ∈ A then 0 else k := by
      rw [hh, ← hid floor]
      change (∑ i ∈ univ \ A, f i) + _ = _
      unfold f
      rw [sum_add_distrib]
      simp only [Finset.sum_ite_eq',mem_sdiff,mem_univ,true_and]
      split_ifs <;> first | contradiction | ring
    by_cases hactive : s ∉ A ∧ 0 < k
    · have hnM : s ∉ M := fun h => hactive.1 (mem_union_left _ (mem_image_of_mem id h))
      have hkpos := (lt_max_iff.mp hactive.2).resolve_right (lt_irrefl _)
      refine ⟨insert s M,z,insert_subset hs hmL,?_,?_,hz,hcost,?_⟩
      · have no (i) (hi : i ∈ M) (a) (ha : a = s ∨ a = next s)
            (hb : a = i ∨ a = next i) : False := by
          have h1 : s ≠ i := fun h => hnM (h.symm ▸ hi)
          have h2 : s ≠ next i := fun h => hactive.1
            (mem_union_right _ (mem_image.mpr ⟨i,hi,h.symm⟩))
          have h3 := hnext i (hM hi)
          grind
        intro i hi j hj a hai haj
        rcases mem_insert.mp hi with ei|hi'
        · subst i
          rcases mem_insert.mp hj with ej|hj'
          · exact ej.symm
          exact (no j hj' a hai haj).elim
        rcases mem_insert.mp hj with ej|hj'
        · subst j
          exact (no i hi' a haj hai).elim
        exact hmatch i hi' j hj' a hai haj
      · intro i hi
        rcases mem_insert.mp hi with rfl|h
        · exact hkpos
        exact hsat i h
      · rw [hdiff,if_neg hactive.1,sum_insert hnM,show k = _ from max_eq_left hkpos.le]
        ring
    · refine ⟨M,z,hmL,hmatch,hsat,hz,hcost,?_⟩
      rw [hdiff]
      split
      · ring
      next h =>
        have hle : k ≤ 0 := le_of_not_gt (fun h' => hactive ⟨h,h'⟩)
        rw [le_antisymm hle hk,add_zero]

end TSP.Improvements20261105
