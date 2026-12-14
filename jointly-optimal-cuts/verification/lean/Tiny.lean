import Classification

open Set MeasureTheory
namespace JointCuts

/-- A singleton feasible family fixes the value at every positive budget. -/
theorem singleton_group_optimum {d : ℕ} (b : ZMod (d+1)) (hb : b ≠ 0)
    (a : Fin d → ℝ) (h : ∀ x ∈ groupCuts b, x = a) (hp : ∀ j, 0 < a j)
    (k : ℕ) [NeZero k] :
    IsGreatest (unionScore '' {A : Fin k → Fin d → ℝ | ∀ i, A i ∈ groupCuts b})
      (1 / ((d.factorial : ℝ) * ∏ j, a j)) := by
  obtain ⟨x,hx⟩ := groupCuts_nonempty b hb
  have ha : a ∈ groupCuts b := (h x hx) ▸ hx
  have he : unionScore (fun _ : Fin k => a) = 1 / ((d.factorial : ℝ) * ∏ j, a j) := by
    have eq : (⋃ _ : Fin k, cutRegion a) = cutRegion a := by
      ext z; simp only [mem_iUnion]; exact ⟨fun h => h.choose_spec, fun h => ⟨0,h⟩⟩
    rw [unionScore,eq, simplex_volume d a hp]
  refine ⟨⟨fun _ => a,fun _ => ha,he⟩,?_⟩
  rintro _ ⟨A,hA,rfl⟩
  rw [show A = fun _ => a from funext (fun i => h _ (hA i)), he]

theorem two_optimum (k : ℕ) [NeZero k] :
    IsGreatest (unionScore '' {A : Fin k → Fin 1 → ℝ |
      ∀ i, A i ∈ groupCuts (1 : ZMod (1+1))}) 1 := by
  have h : ∀ a ∈ groupCuts (1 : ZMod (1+1)), a = ![(1:ℝ)] := by
    rintro _ ⟨p,hp,rfl⟩
    funext i
    fin_cases i
    have hz : p 0 = 0 := hp.1.1.1
    have h1 : p 0 + p 1 = 1 := hp.2 0
    change p 1 = 1
    linarith
  have hh := singleton_group_optimum _ (by decide) _ h (by intro j; fin_cases j; exact one_pos) k
  simpa [Fin.prod_univ_one] using hh

theorem three_optimum (k : ℕ) [NeZero k] :
    IsGreatest (unionScore '' {A : Fin k → Fin 2 → ℝ |
      ∀ i, A i ∈ groupCuts (2 : ZMod (2+1))}) 1 := by
  have h : ∀ a ∈ groupCuts (2 : ZMod (2+1)), a = ![(1:ℝ)/2,1] := by
    rintro _ ⟨p,hp,rfl⟩
    have hz : p 0 = 0 := hp.1.1.1
    have h1 : p 1 + p 1 = 1 := hp.2 1
    have h2 : p 0 + p 2 = 1 := hp.2 0
    funext i
    fin_cases i
    · change p 1 = 1/2; linarith
    · change p 2 = 1; linarith
  have hh := singleton_group_optimum _ (by decide) _ h (by intro j; fin_cases j <;> norm_num) k
  norm_num [Fin.prod_univ_two, Nat.factorial] at hh
  exact hh

end JointCuts
