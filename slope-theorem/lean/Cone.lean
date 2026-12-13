import Local
import Geometry
open Filter Topology Set
noncomputable section
namespace Slope
variable {k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {g : Forms V k} {π ψ : V → ℝ}

def Inherits (π ψ : V → ℝ) := ∀ x y, π (x+y) = π x + π y → ψ (x+y) = ψ x + ψ y
def Support (π : V → ℝ) (g : Forms V k) :=
  ∀ᶠ x in 𝓝 (0:V), ∀ i, Wins g i x → π x = g i x

def Exposed (g : Forms V k) := ∀ i, ∃ x, ∀ j, j ≠ i → g j x < g i x

def Rigid (g : Forms V k) := ∀ q : Forms V k,
  (∀ x i, Wins g i x → Wins q i x) →
  ∃ (c : ℝ) (a : V →ₗ[ℝ] ℝ), ∀ i x, q i x = c * g i x + a x

theorem anchor (sur : Exposed g) (i : Idx k)
    {P : V → Prop} (hp : ∀ᶠ x in 𝓝 0, P x) :
    ∃ p, P p ∧ ∀ᶠ x in 𝓝 p, Wins g i x ∧ P x := by
  obtain ⟨s,hs,op,z⟩ := eventually_nhds_iff.mp hp
  obtain ⟨u,hu⟩ := sur i
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((small u).eventually (op.eventually_mem z))).exists
  refine ⟨divN n u,hs _ hn', ?_⟩
  have w : ∀ᶠ x in 𝓝 (divN n u), ∀ j, g j x ≤ g i x := by
    apply eventually_all.mpr
    intro j
    by_cases h : j = i
    · subst j; exact Eventually.of_forall fun _ => le_rfl
    have lt : g j (divN n u) < g i (divN n u) := by
      simp only [divN,map_smul,smul_eq_mul]
      exact mul_lt_mul_of_pos_left (hu j h) (by positivity)
    exact ((isOpen_lt (g j).continuous_of_finiteDimensional
      (g i).continuous_of_finiteDimensional).eventually_mem lt).mono fun _ h => le_of_lt h
  exact w.and ((op.eventually_mem hn').mono hs)

theorem cone (sur : Exposed g) (supp : Support π g)
    (bd : ∀ x, ψ x ∈ Icc 0 1) (inc : Inherits π ψ) (i : Idx k) :
    ∃ q : V →ₗ[ℝ] ℝ, ∀ᶠ x in 𝓝 0, Wins g i x → ψ x = q x := by
  let P := fun x => ∀ j, Wins g j x → π x = g j x
  have twice : Tendsto (fun x : V => x+x) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : V => x) (𝓝 0) (𝓝 0) from tendsto_id).add tendsto_id
  obtain ⟨p,hp,near⟩ := anchor sur i (P := fun x => P x ∧ ∀ᶠ y in 𝓝 (x+x), P y)
    (Eventually.and supp (twice.eventually (eventually_eventually_nhds.mpr supp)))
  have wp := near.self_of_nhds.1
  have W : ∀ᶠ x in 𝓝 (0:V), Wins g i (p+x) ∧ P (p+x) := by
    have t : Tendsto (fun x => p+x) (𝓝 0) (𝓝 p) := by
      simpa using (tendsto_const_nhds (x := p) (f := 𝓝 (0:V))).add tendsto_id
    exact (t.eventually near).mono fun _ h => ⟨h.1,h.2.1⟩
  let f := fun x => ψ (p+x) - ψ p
  have B (x : V) : f x ∈ Icc (-1) 1 := by
    obtain ⟨a,b⟩ := bd p
    obtain ⟨c,d⟩ := bd (p+x)
    unfold f
    constructor <;> linarith
  have A : ∀ᶠ z : V × V in 𝓝 0, f (z.1+z.2) = f z.1 + f z.2 := by
    have t : Tendsto (fun z : V × V => z.1 + z.2) (𝓝 0) (𝓝 0) := by
      simpa using (continuousAt_fst (p := (0:V × V))).tendsto.add continuousAt_snd.tendsto
    have t' : Tendsto (fun z : V × V => p+p+(z.1+z.2)) (𝓝 0) (𝓝 (p+p)) := by
      simpa using (tendsto_const_nhds (x := p+p)).add t
    have dbl : ∀ᶠ x in 𝓝 (p+p), P x := by exact hp.2
    filter_upwards [continuousAt_fst.tendsto.eventually W,continuousAt_snd.tendsto.eventually W,
      t.eventually W,t'.eventually dbl] with z hx hy hz hd
    have eq : p+z.1+(p+z.2) = p+p+(z.1+z.2) := by abel
    have wh : Wins g i (p+p+(z.1+z.2)) := by
      rw [← eq]; intro j; rw [map_add (g j),map_add (g i)]; exact add_le_add (hx.1 j) (hy.1 j)
    have e := hd i wh
    have a := inc (p+z.1) (p+z.2) (by rw [eq,e,hx.2 i hx.1,hy.2 i hy.1,← eq,map_add])
    have b := inc p (p+(z.1+z.2)) (by rw [← add_assoc,e,hp.1 i wp,hz.2 i hz.1,add_assoc,map_add])
    rw [eq] at a
    rw [← add_assoc] at b
    unfold f
    linarith
  obtain ⟨q,hq⟩ := extend f B A
  refine ⟨q,?_⟩
  filter_upwards [hq,W,show ∀ᶠ x in 𝓝 0, P x from supp] with x ex hx px
  intro wx
  rw [← ex]
  unfold f
  rw [inc p x (by rw [hx.2 i hx.1,hp.1 i wp,px i wx,map_add])]
  ring
end Slope
