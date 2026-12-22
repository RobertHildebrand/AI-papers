import DCube
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I]

variable {J : Type} [Fintype J] [DecidableEq J]
omit [DecidableEq J] in
theorem trans_cap {D : Set (J → ℝ)} (B S : Finset (J → ℝ)) (w : wins D B)
    (b : J → ℝ) (sub : ∀ x ∈ B, x-b ∈ S) : B.card ≤ cap D S := by
  let f := fun x : J → ℝ => x-b
  have hi : Function.Injective f := by intro x y e;exact sub_left_inj.mp e
  rw [← card_image_of_injective _ hi]
  apply cap_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact sub x hx
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨t,ht,h⟩ := w x hx
  refine ⟨t,ht,?_⟩
  intro z hz ne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  unfold f
  rw [map_sub,map_sub]
  have hh := h u hu (fun e => ne (congrArg f e))
  linarith

theorem clip (j : J) (q p : J → ℕ) (N : ℕ) (hn : 0 < N) (eq : p j = N)
    (other : ∀ i, i ≠ j → q i = p i ∧ q i ≤ N) :
    cap (cube j) (rect q) ≤ cap (cube j) (rect p) * (Fintype.card J + 1) := by
  obtain ⟨B,sub,w,e⟩ := best (cube j) (rect q)
  rw [← e]
  by_cases ne : B.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ne]
  choose! u hu heu using fun x (hx : x ∈ B) => (mem_rect _).mp (sub hx)
  have val (x) (hx : x ∈ B) (i : J) : (u x i:ℝ) = x i := congrFun (heu x hx) i
  obtain ⟨z,hz,hmin⟩ := exists_min_image B (fun x => u x j) ne
  have bd (x) (hx : x ∈ B) : u x j ≤ u z j + Fintype.card J * N := by
    by_cases h : z = x
    · subst x; omega
    obtain ⟨t,ht,lt⟩ := w z hz
    have ht' : t ∈ cube j := intrinsicInterior_subset ht
    have hsum (i : J) : t i*z i ≤ (if i = j then z j else 0) + (N:ℝ) := by
      by_cases he : i = j
      · subst i; simp [ht'.1]
      have hu' : z i ≤ N := by
        rw [← val z hz i]
        exact_mod_cast (hu z hz i).le.trans (other i he).2
      have hp : 0 ≤ z i := by rw [← val z hz i];positivity
      simp only [if_neg he,zero_add]
      exact (mul_le_of_le_one_left hp (ht'.2 i).2).trans hu'
    have hb : form t z ≤ z j + (Fintype.card J:ℝ) * N := by
      change (∑ i, t i*z i) ≤ _
      simpa [sum_add_distrib] using sum_le_sum (s:=univ) (fun i _ => hsum i)
    have bot : x j ≤ form t x := by
      have hi : t j*x j ≤ ∑ i, t i*x i := single_le_sum (f:=fun i => t i*x i)
        (fun i _ => mul_nonneg (ht'.2 i).1 (by rw [← val x hx i];positivity)) (mem_univ j)
      rw [ht'.1,one_mul] at hi
      exact hi
    have hh := bot.trans ((lt x hx h).le.trans hb)
    rw [← val x hx j,← val z hz j] at hh
    exact_mod_cast hh
  let f := fun x => (u x j-u z j)/N
  rw [← card_range (Fintype.card J + 1)]
  apply card_le_mul_card_image_of_maps_to (f:=f)
  · intro x hx
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hn).mpr
    rw [add_mul,one_mul]
    have := bd x hx;omega
  intro k _
  let X := B.filter fun x => f x = k
  have wx : wins (cube j) X := by
    intro x hx
    obtain ⟨t,ht,h⟩ := w x (mem_filter.mp hx).1
    exact ⟨t,ht,fun y hy => h y (mem_filter.mp hy).1⟩
  apply trans_cap X (rect p) wx (Pi.single j ((u z j + k*N:ℕ):ℝ))
  intro x hx
  obtain ⟨hb,hk⟩ := mem_filter.mp hx
  change (u x j-u z j)/N = k at hk
  let v := fun i => if i = j then (u x j-u z j)%N else u x i
  refine (mem_rect _).mpr ⟨v,?_,?_⟩
  · intro i
    by_cases h : i = j
    · simpa [v,h,eq] using Nat.mod_lt (u x j-u z j) hn
    simpa [v,h,← (other i h).1] using hu x hb i
  ext i
  by_cases h : i = j
  · subst i
    have h1 := Nat.mod_add_div (u x j-u z j) N
    rw [hk,mul_comm N k] at h1
    have h2 := hmin x hb
    have h3 : (u x j-u z j)%N + (u z j+k*N) = u x j := by omega
    simp only [emb,v,if_true,Pi.sub_apply,Pi.single_eq_same,← val x hb j]
    apply eq_sub_iff_add_eq.mpr
    exact_mod_cast h3
  simp [emb,v,h,val x hb i]
end Sector
