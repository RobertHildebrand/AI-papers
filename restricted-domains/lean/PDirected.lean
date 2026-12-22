import PCap
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Param
open Grid Body
set_option maxHeartbeats 1200000
variable {J N : Type} [Fintype J] [Fintype N]

variable {D : Set (J → ℝ)}
theorem sub_wins {A B : Finset (J → ℝ)} (hw : wins D A) (s : B ⊆ A) : wins D B := by
  intro x hx
  obtain ⟨t,h,hx'⟩ := hw _ (s hx)
  exact ⟨t,h,fun y hy => hx' _ (s hy)⟩

theorem average_d (A P : Finset (J → ℝ)) (h : wins D A)
    (symm : ∃ z, ∀ x ∈ P, z - x ∈ P) :
    A.card * P.card ≤ cap D P * (sums A P).card := by
  obtain ⟨b,hb⟩ := symm
  rw [← card_product]
  let f : (J → ℝ) × (J → ℝ) → (J → ℝ) := fun z => z.1+z.2
  apply card_le_mul_card_image_of_maps_to (f:=f) (fun z hz => mem_image_of_mem _ hz)
  intro t _
  let S := (A ×ˢ P).filter fun z => f z = t
  let g := fun z : (J → ℝ) × (J → ℝ) => b-z.2
  have eq (z) (hz : z ∈ S) : g z = b-t+z.1 := by
    have ht : z.1+z.2 = t := (mem_filter.mp hz).2
    unfold g
    rw [← ht]
    ext i; simp only [Pi.sub_apply,Pi.add_apply]; ring
  have inj : Set.InjOn g (S : Set ((J → ℝ) × (J → ℝ))) := by
    intro x hx y hy e
    have e' := e
    rw [eq x hx,eq y hy] at e'
    exact Prod.ext (add_left_cancel e') (sub_right_inj.mp e)
  change S.card ≤ cap D P
  rw [← card_image_of_injOn inj]
  apply cap_le
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact hb _ (mem_product.mp (mem_filter.mp hz).1).2
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨a,ha,sep⟩ := h _ (mem_product.mp (mem_filter.mp hz).1).1
  refine ⟨a,ha,?_⟩
  intro y hy ne
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  rw [eq z hz,eq w hw] at ne ⊢
  rw [map_add,map_add (form a) (b-t) z.1]
  exact add_lt_add_right (sep w.1 (mem_product.mp (mem_filter.mp hw).1).1
    (fun e => ne (congrArg ((b-t)+·) e))) _

theorem part_d (hD : (intrinsicInterior ℝ D).Nonempty) (S : Finset (J → ℤ)) (hn : S.Nonempty) (hd : 0 < Fintype.card J) :
    ∃ A ⊆ S, (∃ x ∈ A, ∀ y ∈ A, red (mesh J) y = red (mesh J) x) ∧
      cap D (S.image vec) ≤ (mesh J)^Fintype.card J * cap D (A.image vec) := by
  let m := mesh J
  letI : NeZero m := ⟨by unfold m mesh;positivity⟩
  let c := fun b : J → ZMod m => S.filter fun x => red m x = b
  let U : Finset (J → ZMod m) := univ
  obtain ⟨b,hb,hm⟩ := exists_max_image U (fun i => cap D ((c i).image vec)) univ_nonempty
  have ub : cap D (S.image vec) ≤ m^Fintype.card J * cap D ((c b).image vec) := by
    obtain ⟨B,hB,ho,he⟩ := best D (S.image vec)
    let g := fun i => B ∩ ((c i).image vec)
    have sub : B ⊆ U.biUnion g := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hB hy)
      exact mem_biUnion.mpr ⟨red m x,mem_univ _,mem_inter.mpr
        ⟨hy,mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩)⟩⟩
    rw [← he]
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _i ∈ U, cap D ((c b).image vec) := sum_le_sum fun i hi =>
        le_trans (cap_le (B:=g i) inter_subset_right (sub_wins ho inter_subset_left)) (hm i hi)
      _ = _ := by simp [U,ZMod.card]
  have ne : (c b).Nonempty := by
    by_contra! hh
    have bad := (cap_pos hD (hn.image vec)).trans_le ub
    have em : cap D (∅ : Finset (J → ℝ)) = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact (cap_upper D _).trans (by simp [vnum,outer])
    simp [hh,em] at bad
  obtain ⟨x,hx⟩ := ne
  exact ⟨c b,filter_subset _ _,⟨x,hx,fun _ hy =>
    (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm⟩,ub⟩

theorem local_d (S A : Finset (J → ℤ)) (sat : closedZ S) (sub : A ⊆ S)
    {x} (hx : x ∈ A) (same : ∀ y ∈ A, red (mesh J) y = red (mesh J) x)
    (hd : 0 < Fintype.card J) (T : ℕ) (e : J ≃ Fin (Fintype.card J))
    (stop : Set.InjOn (red (4*mesh J*2^T)) (addZ S S : Set (J → ℤ))) :
    let q := counts A T e
    ∃ a b, Submodule.span (ZMod 2) (Set.range (fun i => red 2 (a i))) = ⊤ ∧ gridZ a b q ⊆ S ∧
      cap D ((gridZ a b q).image vec) ≤ cap D (S.image vec) ∧
      cap D (A.image vec) ≤ (4*mesh J)^Fintype.card J * cap D ((gridZ a b q).image vec) := by
  intro q
  let w := fun i => level (dirs A) T (e i)
  obtain ⟨a,ha,ha'⟩ := parity_basis e (dirs A) (decreasing A) T
  obtain ⟨b,hb⟩ := place A hx same hd a w ha'
  let P := gridZ a b q
  have ps : P ⊆ S := fun z hz => sat z (convexHull_mono (𝕜:=ℝ)
    (show (↑(A.image vec) : Set (J → ℝ)) ⊆ ↑(S.image vec) from fun _ h => Finset.image_mono vec sub h) (hb z hz))
  obtain ⟨pc,_⟩ := grid_eq a b q (lift_basis a ha)
  have pr : P.card = 2^(∑ j ∈ range T, rank (dirs A) j) := by
    rw [← level_sum (dirs A) T e,← prod_pow_eq_pow_sum]
    exact pc
  refine ⟨a,b,ha,ps,cap_mono D (Finset.image_mono vec ps),?_⟩
  have subS : addZ A P ⊆ addZ S S := Finset.image_mono _ (product_subset_product sub ps)
  have cen := cloud_census A (addZ A P) T hd (stop.mono subS) (by
    intro z hz
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,hv⟩ := mem_product.mp h
    change (1/2:ℝ) • vec (u+v) ∈ _
    rw [vadd,smul_add]
    exact cv_cloud A (in_cloud hu) (hb v hv) (by norm_num) (by norm_num) (by norm_num))
  rw [← pr] at cen
  obtain ⟨B,hB,ho,he⟩ := best D (A.image vec)
  have h := average_d B (P.image vec) ho (flip_grid a b q)
  have hsum : sums B (P.image vec) ⊆ (addZ A P).image vec := by
    rw [← real_sum]
    exact Finset.image_mono _ (product_subset_product hB (Subset.refl _))
  have hcard := (card_le_card hsum).trans (card_image_le.trans cen)
  have bound := h.trans (Nat.mul_le_mul_left _ hcard)
  rw [card_image_of_injective _ vinj,he] at bound
  have hp : P.card > 0 := by rw [pr]; positivity
  apply Nat.le_of_mul_le_mul_right _ hp
  exact bound.trans_eq (by ring)
theorem directed (hD : (intrinsicInterior ℝ D).Nonempty) (S : Finset (J → ℤ)) (sat : closedZ S) (hn : S.Nonempty)
    (hd : 0 < Fintype.card J) (j : J) :
    ∃ (q : J → ℕ) (a : J → J → ℤ) (b : J → ℤ),
      (∀ i, ∃ k : ℕ, q i = 2^k) ∧ (∀ i, q i ≤ q j) ∧ oddBasis a ∧
      gridZ a b q ⊆ S ∧ cap D ((gridZ a b q).image vec) ≤ cap D (S.image vec) ∧
      cap D (S.image vec) ≤ loss J * cap D ((gridZ a b q).image vec) := by
  obtain ⟨A,sub,⟨x,hx,same⟩,ub⟩ := part_d hD S hn hd
  obtain ⟨T,stop⟩ := stop_exists (addZ S S) (4*mesh J) (by unfold mesh;positivity)
  let g := Fintype.equivFin J
  let e := g.trans (Equiv.swap (g j) ⟨0,hd⟩)
  have zero : (e j).val = 0 := by simp [e]
  obtain ⟨a,b,ha,hb,hl,hu⟩ := local_d (D:=D) S A sat sub hx same hd T e stop
  refine ⟨counts A T e,a,b,fun i => ⟨level (dirs A) T (e i),rfl⟩,?_,ha,hb,hl,?_⟩
  · intro i
    apply Nat.pow_le_pow_right (by decide : 1 ≤ 2)
    unfold level
    apply card_le_card
    exact fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1,lt_of_le_of_lt
      (show (e j).val ≤ (e i).val by rw [zero];exact Nat.zero_le _) (mem_filter.mp hk).2⟩
  · unfold loss
    rw [mul_assoc]
    exact ub.trans (Nat.mul_le_mul_left _ hu)


end Param
