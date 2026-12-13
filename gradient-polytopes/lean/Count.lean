import Merge
open Set Filter Topology
open scoped Classical
noncomputable section
namespace Slope
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {A β : ℝ}
def layer (A β : ℝ) (z : ℝ × (V →ₗ[ℝ] ℝ)) : (ℝ × V) →ₗ[ℝ] ℝ :=
  (1/(A+β)) • ((LinearMap.toSpanSingleton ℝ ℝ (β*z.1)).coprod
    ((A*(1-β*z.1)) • z.2))
theorem layerVal (A β t s : ℝ) (p : V →ₗ[ℝ] ℝ) (x : V) :
    layer A β (s,p) (t,x) = (β*s*t + A*(1-β*s)*p x)/(A+β) := by
  simp [layer,LinearMap.toSpanSingleton]; ring

def slopes (f : ℝ → ℝ) : Set ℝ :=
  {s | ∃ t, ∀ᶠ h in 𝓝 (0:ℝ), f (t+h) = f t + s*h}
def grads (g : V → ℝ) : Set (V →ₗ[ℝ] ℝ) :=
  {p | ∃ x, ∀ᶠ h in 𝓝 (0:V), g (x+h) = g x + p h}

theorem layerCount (pa : 0 < A) (pb : 0 < β)
    (S : Set ℝ) (T : Set (V →ₗ[ℝ] ℝ)) (hs : S.Finite) (ht : T.Finite) (ne : T.Nonempty) :
    (layer A β '' (S ×ˢ T)).ncard =
      if 1/β ∈ S then 1+(S.ncard-1)*T.ncard else S.ncard*T.ncard := by
  classical
  have d := add_pos pa pb
  have fst (s t : ℝ) (p q : V →ₗ[ℝ] ℝ) (e : layer A β (s,p) = layer A β (t,q)) :
      s = t := by
    have r := DFunLike.congr_fun e (1,0)
    simp only [layerVal,map_zero,mul_zero,add_zero,mul_one] at r
    exact mul_left_cancel₀ pb.ne' ((div_left_inj' d.ne').mp r)
  have inj (B : Set ℝ) (hn : 1/β ∉ B) : InjOn (layer A β) (B ×ˢ T) := by
    rintro ⟨s,p⟩ ⟨hs',_⟩ ⟨t,q⟩ _ e
    have a := fst _ _ _ _ e
    subst t
    have u : 1-β*s ≠ 0 := by
      intro h; apply hn
      rw [show 1/β=s by rw [div_eq_iff pb.ne']; linarith]; exact hs'
    have eq : p = q := by
      ext x
      have r := DFunLike.congr_fun e (0,x)
      simp only [layerVal,mul_zero,zero_add] at r
      exact mul_left_cancel₀ (mul_ne_zero pa.ne' u) ((div_left_inj' d.ne').mp r)
    rw [eq]
  split
  next h =>
    obtain ⟨p,hp⟩ := ne
    let B := S \ {1/β}
    have hn : 1/β ∉ B := fun h => h.2 rfl
    have eq : layer A β '' (S ×ˢ T) = insert (layer A β (1/β,p)) (layer A β '' (B ×ˢ T)) := by
      ext l
      constructor
      · rintro ⟨⟨s,q⟩,⟨a,b⟩,rfl⟩
        by_cases e : s = 1/β
        · subst s; left; apply LinearMap.ext; rintro ⟨t,x⟩; simp [layerVal,pb.ne']
        · exact Or.inr ⟨(s,q),⟨⟨a,e⟩,b⟩,rfl⟩
      · rintro (rfl|⟨⟨s,q⟩,⟨a,b⟩,rfl⟩)
        · exact ⟨(1/β,p),⟨h,hp⟩,rfl⟩
        · exact ⟨(s,q),⟨a.1,b⟩,rfl⟩
    have notin : layer A β (1/β,p) ∉ layer A β '' (B ×ˢ T) := by
      rintro ⟨⟨s,q⟩,⟨a,_⟩,e⟩; exact a.2 (fst _ _ _ _ e)
    have hf : B.Finite := hs.sdiff
    rw [eq,ncard_insert_of_notMem notin ((hf.prod ht).image _),
      (inj B hn).ncard_image,ncard_prod,ncard_sdiff_singleton_of_mem h,add_comm]
  next h => rw [(inj S h).ncard_image,ncard_prod]
end Slope
