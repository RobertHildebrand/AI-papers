import Scale
open MeasureTheory Set Delta
open scoped Pointwise Topology
noncomputable section
namespace Radial
variable {n : ℕ} {L : Set (V n)} {x y z : V n}

def joinBody (L : Set (V n)) := convexHull ℝ
  ((L ×ˢ {(0:V n)}) ∪ ({(0:V n)} ×ˢ L))

lemma join_mem (cv : Convex ℝ L) (hz : 0 ∈ L) :
    (x,y) ∈ joinBody L ↔ ∃ t ∈ Icc (0:ℝ) 1, x ∈ t • L ∧ y ∈ (1-t) • L := by
  unfold joinBody
  rw [(cv.prod (convex_singleton (0:V n))).convexHull_union
    ((convex_singleton _).prod cv) ⟨(0,0),hz,rfl⟩ ⟨(0,0),rfl,hz⟩,mem_convexJoin]
  constructor
  · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,⟨w,q⟩,⟨hw,hq⟩,t,s,ht,hs,eq,e⟩
    change v = 0 at hv
    change w = 0 at hw
    subst v w
    rw [show s=1-t by linarith] at e
    exact ⟨t,⟨ht,by linarith⟩,⟨u,hu,by simpa using congrArg Prod.fst e⟩,
      ⟨q,hq,by simpa using congrArg Prod.snd e⟩⟩
  · rintro ⟨t,ht,⟨u,hu,rfl⟩,⟨q,hq,rfl⟩⟩
    exact ⟨(u,0),⟨hu,rfl⟩,(0,q),⟨rfl,hq⟩,t,1-t,ht.1,sub_nonneg.mpr ht.2,
      by ring,by ext <;> simp⟩

lemma join_compact (h : IsCompact L) (cv : Convex ℝ L) (hz : 0 ∈ L) :
    IsCompact (joinBody L) := by
  let f := fun p : ℝ × V n × V n => (p.1 • p.2.1,(1-p.1) • p.2.2)
  have eq : joinBody L = f '' (Icc (0:ℝ) 1 ×ˢ L ×ˢ L) := by
    ext ⟨x,y⟩
    rw [join_mem cv hz]
    constructor
    · rintro ⟨t,ht,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩⟩
      exact ⟨(t,u,v),⟨ht,hu,hv⟩,rfl⟩
    · rintro ⟨⟨t,u,v⟩,⟨ht,hu,hv⟩,e⟩
      exact ⟨t,ht,⟨u,hu,congrArg Prod.fst e⟩,⟨v,hv,congrArg Prod.snd e⟩⟩
  rw [eq]
  exact (isCompact_Icc.prod (h.prod h)).image (by unfold f; fun_prop)

lemma join_left (cv : Convex ℝ L) (hz : 0 ∈ L) (p : (x,y) ∈ joinBody L) : x ∈ L := by
  obtain ⟨t,ht,h,_⟩ := (join_mem cv hz).mp p
  simpa using scale_mono cv hz ht.1 ht.2 h

lemma join_right (cv : Convex ℝ L) (hz : 0 ∈ L) (p : (x,y) ∈ joinBody L) :
    y ∈ (1-small L x) • L := by
  obtain ⟨t,ht,h,q⟩ := (join_mem cv hz).mp p
  exact scale_mono cv hz (sub_nonneg.mpr ht.2) (sub_le_sub_left (small_le ht h) 1) q

def reflectBody (L : Set (V n)) := convexHull ℝ (L ∪ -L)

lemma lift_diff (cv : Convex ℝ L) (hz : 0 ∈ L) (h : z ∈ reflectBody L) :
    ∃ x, (x,x-z) ∈ joinBody L := by
  unfold reflectBody at h
  rw [cv.convexHull_union cv.neg ⟨0,hz⟩ ⟨0,by simpa using hz⟩,mem_convexJoin] at h
  obtain ⟨u,hu,v,hv,t,s,ht,hs,eq,rfl⟩ := h
  refine ⟨t • u,(join_mem cv hz).mpr ⟨t,⟨ht,by linarith⟩,⟨u,hu,rfl⟩,-v,hv,?_⟩⟩
  simp [show 1-t=s by linarith]

lemma join_tile (cv : Convex ℝ L) (hz : 0 ∈ L)
    (hk : IsCompact (reflectBody L)) (h : z ∈ reflectBody L) :
    ∃ a, ∀ x : V n, x-a ∈ ((1-small (reflectBody L) z)/2) • L →
      (x,x-z) ∈ joinBody L := by
  obtain ⟨ht,v,hv,eq⟩ := small_mem hk h
  let t := small (reflectBody L) z
  change t • v = z at eq
  obtain ⟨u,hu⟩ := lift_diff cv hz hv
  refine ⟨t • u,?_⟩
  rintro x ⟨w,hw,he⟩
  change ((1-t)/2) • w = x-t • u at he
  have d : ((1/2:ℝ) • w,(1/2:ℝ) • w) ∈ joinBody L :=
    (join_mem cv hz).mpr ⟨1/2,⟨by norm_num,by norm_num⟩,⟨w,hw,rfl⟩,w,hw,by norm_num⟩
  have p := (convex_convexHull ℝ _ : Convex ℝ (joinBody L)) hu d ht.1
    (sub_nonneg.mpr ht.2) (by ring)
  change (t • u + (1-t) • ((1/2:ℝ) • w),t • (u-v) + (1-t) • ((1/2:ℝ) • w)) ∈ _ at p
  rw [smul_smul,← div_eq_mul_one_div,he,smul_sub,eq] at p
  have e1 : t • u + (x-t • u) = x := by abel
  have e2 : t • u - z + (x-t • u) = x-z := by abel
  rwa [e1,e2] at p#print axioms join_tile
end Radial
