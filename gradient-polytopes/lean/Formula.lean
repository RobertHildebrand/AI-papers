import Grads
import GmiFacet
open Filter Set Topology
open scoped Classical
namespace Slope
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A β : ℝ} {f : ℝ → ℝ} {g : V → ℝ}

theorem piecesRich {k : ℕ} {a : Forms V k} (p : Pieces g a) : Rich g := by
  intro x t ht
  obtain ⟨i,s,c,op,_,hx,_,aff⟩ := (p.cover x).self_of_nhds
  obtain ⟨y,hy,hs⟩ := mem_closure_iff_nhds.mp hx t ht
  refine ⟨y,hy,a i,?_⟩
  have shift : Tendsto (fun v => y+v) (𝓝 0) (𝓝 y) := by
    simpa [Pi.add_def] using (continuous_const.add continuous_id : Continuous (fun a : V => y+a)).tendsto 0
  unfold AffAt
  filter_upwards [shift.eventually (op.eventually_mem hs)] with v hv
  rw [aff _ (subset_closure hv),aff _ (subset_closure hs),map_add]; ring

theorem Rich.existsGrad (r : Rich g) : (grads g).Nonempty := by
  obtain ⟨x,_,p,hp⟩ := r 0 univ univ_mem
  exact ⟨p,x,hp⟩

theorem gmiSlopes (p : 0 < β) (q : β < 1) :
    slopes (gmi β) = {1/β, -1/(1-β)} := by
  ext s
  constructor
  · rintro ⟨t,h⟩
    have a := Int.fract_nonneg t
    have l := Int.fract_lt_one t
    have e (u : ℝ) : gmi β (t+u) = gmi β (Int.fract t+u) := by
      rw [show t+u=Int.fract t+u+↑⌊t⌋ by linarith [Int.self_sub_fract t],gper]
    obtain ⟨r,pr,hr⟩ := Metric.eventually_nhds_iff.mp h
    have step (u : ℝ) (h0 : 0 < u) (hu : u < r) :
        gmi β (Int.fract t+u) = gmi β (Int.fract t) + s*u := by
      rw [← e,fracG,hr (y := u) (by simpa [Real.dist_eq,abs_of_pos h0] using hu)]
    rcases lt_or_ge (Int.fract t) β with b|b
    · left
      obtain ⟨u,pu,eu⟩ := exists_between (lt_min pr (sub_pos.mpr b))
      obtain ⟨h1,h2⟩ := lt_min_iff.mp eu
      have z := step u pu h1
      rw [leftG p q (by linarith) (by linarith),leftG p q a b.le] at z
      apply mul_right_cancel₀ pu.ne'
      rw [add_div] at z
      simp only [div_eq_mul_inv] at z ⊢; linarith
    · right
      obtain ⟨u,pu,eu⟩ := exists_between (lt_min pr (sub_pos.mpr l))
      obtain ⟨h1,h2⟩ := lt_min_iff.mp eu
      have z := step u pu h1
      rw [rightG p q (by linarith) (by linarith),rightG p q b l.le] at z
      apply mul_right_cancel₀ pu.ne'
      rw [show 1-(Int.fract t+u)=1-Int.fract t-u by ring,sub_div] at z
      simp only [div_eq_mul_inv] at z ⊢; linarith
  · rintro (rfl|rfl)
    · refine ⟨β/2,?_⟩
      filter_upwards [Ioo_mem_nhds (show -β/2 < (0:ℝ) by linarith)
        (show (0:ℝ) < β/2 by linarith)] with u hu
      obtain ⟨a,b⟩ := hu
      rw [leftG p q (by linarith) (by linarith),leftG p q (by linarith) (by linarith)]; ring
    · refine ⟨(1+β)/2,?_⟩
      filter_upwards [Ioo_mem_nhds (show (β-1)/2 < (0:ℝ) by linarith)
        (show (0:ℝ) < (1-β)/2 by linarith)] with u hu
      obtain ⟨a,b⟩ := hu
      rw [rightG p q (by linarith) (by linarith),rightG p q (by linarith) (by linarith)]; ring

variable [FiniteDimensional ℝ V]
theorem mergeCount (pa : 0 < A) (pb : 0 < β) (rich : Rich g)
    (hs : (slopes f).Finite) (ht : (grads g).Finite) :
    (grads (merge A β f g)).ncard =
      if 1/β ∈ slopes f then 1+((slopes f).ncard-1)*(grads g).ncard
      else (slopes f).ncard*(grads g).ncard := by
  rw [mergeGrads pa pb rich,layerCount pa pb _ _ hs ht rich.existsGrad]

theorem gmiCount (pa : 0 < A) (pb : 0 < β) (q : β < 1) (rich : Rich g)
    (ht : (grads g).Finite) :
    (grads (merge A β (gmi β) g)).ncard = 1 + (grads g).ncard := by
  have hs := gmiSlopes pb q
  have ne : 1/β ≠ -1/(1-β) :=
    ne_of_gt (lt_trans (div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr q)) (by positivity))
  rw [mergeCount pa pb rich (by rw [hs]; exact toFinite _) ht,hs,ncard_pair ne]
  simp
end Slope
#print axioms Slope.mergeCount
#print axioms Slope.gmiCount
