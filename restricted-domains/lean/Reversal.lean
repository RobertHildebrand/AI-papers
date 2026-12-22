import Edge
import Zono
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {N T J L : Type} [Fintype N] [Fintype T] [Fintype J] [Fintype L]
variable {A : Finset (N → ℝ)} {c : T → N → ℤ}
set_option maxHeartbeats 1000000

theorem edge_reversal (hn : A.Nonempty) (t u : T → ℝ)
    (dis : Disjoint (optimal A c t) (optimal A c u)) :
    ∃ x y, EdgePair A x y ∧ evalObj c t y < evalObj c t x ∧ evalObj c u x < evalObj c u y := by
  let f := evalObj c t
  let g := evalObj c u
  obtain ⟨v,hv,hf⟩ := exists_max_image A f hn
  obtain ⟨x,hx,mx⟩ := exists_max_image (topSet A f v) g
    ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  obtain ⟨hx',xe⟩ := mem_filter.mp hx
  have top (z) (hz : z ∈ A) : f z ≤ f x := by rw [xe]; exact hf z hz
  have better : ∃ y ∈ A, g x < g y := by
    by_contra! h
    apply Set.disjoint_left.mp dis (show x ∈ optimal A c t from
      ⟨gen_mem hx',(opt_hull _ f _ top).1⟩)
    exact ⟨gen_mem hx',(opt_hull _ g _ h).1⟩
  obtain ⟨r,hr,y,hy,lt,eq⟩ := first_contact A f g (x:=x) better (fun z hz _ => top z hz)
    (fun a ha h b hb k => le_trans (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (top b hb)) (sub_nonneg.mpr h.le))
      (mul_nonneg (sub_nonneg.mpr (top a ha)) (sub_nonneg.mpr k.le)))
  have hlt : f y < f x := lt_of_le_of_ne (top y hy)
    (fun e => lt.not_ge (mx y (mem_filter.mpr ⟨hy,e.trans xe⟩)))
  have pos : 0 < r := by
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at eq
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr lt.le)]
  obtain ⟨j,hj,k,hk,low,ed⟩ := extract_edge A (topSet A (f+r • g) x) g
    (.cut .start _ x hx' hr) ⟨x,mem_filter.mpr ⟨hx',rfl⟩,y,mem_filter.mpr ⟨hy,eq⟩,lt⟩
  have e := (mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at e
  refine ⟨j,k,ed,?_,low⟩
  change f k < f j
  linarith [mul_pos pos (sub_pos.mpr low)]

theorem edge_bound (hn : A.Nonempty) {D : Set (T → ℝ)} {U : Set (J → ℝ)}
    (a : L → J → ℝ) (b : L → ℝ) (g : (T → ℝ) → J → ℝ)
    (hg : Set.MapsTo g D U) (hc : Convex ℝ U)
    (proper : ∀ i, ∃ y ∈ U, side a b y i ≠ 0)
    (walls : ∀ x y, EdgePair A x y →
      (∃ t ∈ D, evalObj c t y < evalObj c t x) →
      (∃ u ∈ D, evalObj c u x < evalObj c u y) →
      ∃ i r, r ≠ (0:ℝ) ∧ ∀ t ∈ D, side a b (g t) i = r*(evalObj c t x-evalObj c t y)) :
    (criticalRegions A c D).ncard ≤ (active a b U).card ∧
    (active a b U).card ≤ ∑ k ∈ range (Fintype.card J+1), (Fintype.card L).choose k := by
  refine ⟨wall_bound hn g hg hc proper ?_,active_count a b U⟩
  intro t ht u hu hd
  obtain ⟨x,y,ed,h,k⟩ := edge_reversal hn t u hd
  obtain ⟨i,r,ne,e⟩ := walls x y ed ⟨t,ht,h⟩ ⟨u,hu,k⟩
  refine ⟨i,?_⟩
  rw [e t ht,e u hu,mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_self_pos.mpr ne)
    (mul_neg_of_pos_of_neg (sub_pos.mpr h) (sub_neg.mpr k))
end Grid
