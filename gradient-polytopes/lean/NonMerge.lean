import Formula
open Set Filter Topology
namespace Slope
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {A β : ℝ} {f : ℝ → ℝ} {g : V → ℝ}
abbrev DualV (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →ₗ[ℝ] ℝ
def NoParallel (B : Set (DualV V)) :=
  ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B, ∀ z ∈ B,
  u ≠ v → w ≠ z → u ≠ w → u ≠ z → ∀ c : ℝ, u-v ≠ c • (w-z)
def FewInSlice (B : Set (DualV V)) (n : ℕ) :=
  ∀ x : V, x ≠ 0 → ∀ c : ℝ, {u ∈ B | u x = c}.ncard ≤ n

theorem obstruct (pa : 0 < A) (pb : 0 < β)
    (S : Set ℝ) (T : Set (DualV V)) (nt : ∃ p ∈ T, ∃ q ∈ T, p ≠ q)
    (n : ℕ) (few : FewInSlice (layer A β '' (S ×ˢ T)) n)
    (np : NoParallel (layer A β '' (S ×ˢ T))) :
    (layer A β '' (S ×ˢ T)).ncard ≤ n+1 := by
  obtain ⟨p,hp,q,hq,diff⟩ := nt
  let B := layer A β '' (S ×ˢ T)
  let u (s : ℝ) (r : DualV V) := layer A β (s,r)
  have d := add_pos pa pb
  have mem (s : ℝ) (h : s ∈ S) (v) (hv : v ∈ T) : u s v ∈ B := ⟨(s,v),⟨h,hv⟩,rfl⟩
  have val (s : ℝ) (v : DualV V) : u s v (1,0) = β*s/(A+β) := by simp [u,layerVal]
  have ne (s) (h : 1-β*s ≠ 0) : u s p ≠ u s q := by
    intro e
    apply diff
    ext x
    have r := DFunLike.congr_fun e (0,x)
    simp only [u,layerVal,mul_zero,zero_add] at r
    exact mul_left_cancel₀ (mul_ne_zero pa.ne' h) ((div_left_inj' d.ne').mp r)
  have onlyOne (s t : ℝ) (hs : s ∈ S) (ht : t ∈ S)
      (a : 1-β*s ≠ 0) (b : 1-β*t ≠ 0) : s = t := by
    by_contra notEq
    have sep (v : DualV V) : u s p ≠ u t v := by
      intro e
      have r := DFunLike.congr_fun e (1,0)
      rw [val,val] at r
      exact notEq (mul_left_cancel₀ pb.ne' ((div_left_inj' d.ne').mp r))
    apply np _ (mem s hs p hp) _ (mem s hs q hq) _ (mem t ht p hp) _ (mem t ht q hq)
      (ne s a) (ne t b) (sep p) (sep q) ((1-β*s)/(1-β*t))
    apply LinearMap.ext
    rintro ⟨r,x⟩
    simp only [LinearMap.sub_apply, LinearMap.smul_apply,smul_eq_mul,u,layerVal]
    field_simp
    ring
  let c := u (1/β) p
  have collapse (s : ℝ) (v : DualV V) (h : 1-β*s = 0) : u s v = c := by
    have e : s = 1/β := by rw [eq_div_iff pb.ne']; linarith
    subst s
    apply LinearMap.ext
    rintro ⟨r,x⟩
    simp [c,u,layerVal,pb.ne']
  by_cases finite : B.Finite
  · by_cases h : ∃ s ∈ S, 1-β*s ≠ 0
    · obtain ⟨s,hs,hn⟩ := h
      let W := {v ∈ B | v (1,0) = β*s/(A+β)}
      have sub : B ⊆ insert c W := by
        rintro _ ⟨⟨t,v⟩,⟨ht,hv⟩,rfl⟩
        by_cases e : 1-β*t = 0
        · exact Or.inl (collapse _ _ e)
        · have st := onlyOne s t hs ht hn e
          subst t; exact Or.inr ⟨mem s hs v hv,val s v⟩
      have fw : W.Finite := finite.subset fun _ h => h.1
      exact (ncard_le_ncard sub (fw.insert _)).trans
        ((ncard_insert_le _ _).trans (Nat.add_le_add_right (few (1,0) (by simp) _) _))
    · have sb : B ⊆ {c} := by
        rintro _ ⟨⟨s,v⟩,⟨hs,_⟩,rfl⟩
        exact collapse s v (by by_contra e; exact h ⟨s,hs,e⟩)
      exact (ncard_le_ncard sb).trans (by simp)
  · rw [show (layer A β '' (S ×ˢ T)).ncard = 0 from Set.Infinite.ncard finite]
    omega
end Slope
