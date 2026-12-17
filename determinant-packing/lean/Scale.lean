import Signed
import Mathlib.Analysis.Convex.Join
open MeasureTheory Set Delta
open scoped Pointwise Topology
noncomputable section
namespace Radial
variable {n : ℕ} {L : Set (V n)}

def graphScale (L : Set (V n)) := {p : V n × ℝ | p.2 ∈ Icc (0:ℝ) 1 ∧ p.1 ∈ p.2 • L}
def small (L : Set (V n)) (x : V n) := sInf {t : ℝ | (x,t) ∈ graphScale L}

lemma graph_compact (h : IsCompact L) : IsCompact (graphScale L) := by
  have eq : graphScale L = (fun p : V n × ℝ => (p.2 • p.1,p.2)) '' (L ×ˢ Icc (0:ℝ) 1) := by
    ext ⟨x,t⟩
    constructor
    · rintro ⟨ht,y,hy,e⟩
      exact ⟨(y,t),⟨hy,ht⟩,Prod.ext e rfl⟩
    · rintro ⟨⟨y,s⟩,⟨hy,hs⟩,e⟩
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨hs,y,hy,rfl⟩
  rw [eq]
  exact (h.prod isCompact_Icc).image (by fun_prop)

theorem small_mem (h : IsCompact L) {x : V n} (hx : x ∈ L) :
    small L x ∈ Icc (0:ℝ) 1 ∧ x ∈ small L x • L := by
  let S := {t : ℝ | (x,t) ∈ graphScale L}
  have hc : IsClosed S := (graph_compact h).isClosed.preimage
    (show Continuous (fun t : ℝ => (x,t)) by fun_prop)
  have cp : IsCompact S := isCompact_Icc.of_isClosed_subset hc (fun _ ht => ht.1)
  exact cp.sInf_mem ⟨1,⟨zero_le_one,le_rfl⟩,by simpa using hx⟩

lemma scale_mono (cv : Convex ℝ L) (hz : 0 ∈ L) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : s • L ⊆ t • L := by
  rcases eq_or_lt_of_le (hs.trans hst) with e|ht
  · rw [show s=t by linarith]
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨(s/t) • x,cv.smul_mem_of_zero_mem hz hx
    ⟨div_nonneg hs ht.le,(div_le_one ht).mpr hst⟩,by dsimp; rw [smul_smul,mul_div_cancel₀ _ ht.ne']⟩

lemma small_le {x : V n} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ t • L) :
    small L x ≤ t := csInf_le (show BddBelow {s : ℝ | (x,s) ∈ graphScale L} from
      ⟨0,fun _ hs => hs.1.1⟩) ⟨ht,hx⟩

#print axioms small_mem
end Radial
