import GenuineMerge
import Pair
open Set Filter Topology
noncomputable section
namespace Slope
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g : V → ℝ} {B : Set (V →ₗ[ℝ] ℝ)} {A β : ℝ}

theorem nextTemplates (t : Templates g B) (fin : B.Finite) (pb : 0 < β) (q : β < 1)
    (A : ℝ) : ∃ C, Set.Finite C ∧ Templates (merge A β (gmi β) g) C := by
  let S : Set ℝ := {1/β,-1/(1-β)}
  refine ⟨layer A β '' (S ×ˢ B), ((show S.Finite from toFinite _).prod fin).image _,?_⟩
  intro x
  have c : Continuous (fun y : ℝ × V => y.1-A*g y.2) :=
    continuous_fst.sub (continuous_const.mul ((t.cont fin).comp continuous_snd))
  filter_upwards [(continuous_snd.tendsto x).eventually (t x.2),
    (c.tendsto x).eventually (gmiTemplates pb q _)] with y hy hz
  obtain ⟨p,hp,e⟩ := hy
  obtain ⟨a,ha,d⟩ := hz
  obtain ⟨s,hs,rfl⟩ : ∃ s ∈ S, a = s • unitForm := by
    rcases ha with h|h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  refine ⟨_,⟨(s,p),⟨hs,hp⟩,rfl⟩,?_⟩
  rw [show y-x = (y.1-x.1,y.2-x.2) by rfl,layerVal]
  simp only [LinearMap.smul_apply,smul_eq_mul,unitForm,LinearMap.id_apply] at d
  unfold merge
  rw [d,e]
  ring

def Tower : ℕ → (V : Type) → [NormedAddCommGroup V] → [NormedSpace ℝ V] →
    AddSubgroup V → V → (V → ℝ) → ℕ → Prop
  | 0, _, _, _, L, b, g, m => Facet L b g ∧ Genuine g ∧ (grads g).ncard = m ∧
      ∃ C, Set.Finite C ∧ Templates g C
  | j+1, _, _, _, L, b, g, m => ∀ A β : ℝ, 0 < A → 0 < β → β < 1 →
      Tower j (ℝ × _) (integers.prod L) (β+A,b) (merge A β (gmi β) g) m

theorem iterateGmi (j : ℕ) {L : AddSubgroup V} {b : V} (m : MinimalValid L b g)
    (gen : Genuine g) (t : Templates g B) (fin : B.Finite) :
    Tower (j+1) V L b g ((grads g).ncard + j + 1) := by
  induction j generalizing V with
  | zero =>
    rw [Tower]
    intro A β pa pb q
    obtain ⟨C,hC,tc⟩ := nextTemplates t fin pb q A
    rw [Tower]
    refine ⟨gmiOuter pb q m (t.cont fin).continuousAt pa,
      mergeGenuine (gmiLaws pb q) gen pa pb,?_,C,hC,tc⟩
    rw [gmiCount pa pb q (t.rich fin) (fin.subset (t.gradSub fin))]
    omega
  | succ j ih =>
    rw [Tower]
    intro A β pa pb q
    obtain ⟨C,hC,tc⟩ := nextTemplates t fin pb q A
    have h := ih (merge_laws (gmiLaws pb q) (laws m) pa pb
      (fun _ h k => leftG pb q h k)).minimal (mergeGenuine (gmiLaws pb q) gen pa pb) tc hC
    rw [gmiCount pa pb q (t.rich fin) (fin.subset (t.gradSub fin))] at h
    convert h using 1; omega
end Slope

namespace Slope
theorem threeN {n : ℕ} (hn : 2 ≤ n) {b : ℝ} {g : ℝ → ℝ}
    (m : MinimalValid integers b g) {B : Set (ℝ →ₗ[ℝ] ℝ)}
    (t : Templates g B) (fin : B.Finite) (count : (grads g).ncard = 2*n+1) :
    Tower (n-1) ℝ integers b g (3*n) := by
  have gen : Genuine g := by
    intro v hv
    by_contra h
    have e := hv 0 (b/v)
    rw [zero_add,smul_eq_mul,div_mul_cancel₀ _ h,(laws m).one,(laws m).zero] at e
    norm_num at e
  have r := iterateGmi (n-2) m gen t fin
  rw [count,show n-2+1=n-1 by omega,show 2*n+1+(n-2)+1=3*n by omega] at r
  exact r
end Slope
