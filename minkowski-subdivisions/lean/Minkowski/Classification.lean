import Minkowski.Geometry
open scoped Pointwise
namespace Minkowski
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {P : Set (Set (Vec ι))}
def links (P : Set (Set (Vec ι))) : Set (Pair ι) :=
  {e | e.i < e.j ∧ e.s ≠ 0 ∧ Tiled P (Link e.i e.j e.s)}

omit [Fintype ι] [LinearOrder ι] in
theorem swap_link {i j : ι} {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Link i j s = Link j i s := by
  ext x
  change x i = s*x j ↔ x j = s*x i
  rcases hs with rfl|rfl <;> constructor <;> intro h <;> linarith

theorem paired (G : Grid P) : Matching (links P) := by
  refine ⟨fun _ h => h.1.ne,fun _ h => G.sign h.1.ne h.2.1 h.2.2,?_⟩
  rintro ⟨i,j,s⟩ he ⟨k,l,t⟩ hf m hm hn
  change i < j ∧ s ≠ 0 ∧ Tiled P (Link i j s) at he
  change k < l ∧ t ≠ 0 ∧ Tiled P (Link k l t) at hf
  obtain ⟨a,b,c⟩ := he
  obtain ⟨d,e,f⟩ := hf
  have c' : Tiled P (Link j i s) := by rwa [swap_link (G.sign a.ne b c)]
  have f' : Tiled P (Link l k t) := by rwa [swap_link (G.sign d.ne e f)]
  change m = i ∨ m = j at hm
  change m = k ∨ m = l at hn
  have sides : i = k ∧ j = l := by
    rcases hm with h|h <;> rcases hn with g|g <;> subst m
    · subst k
      exact ⟨rfl,G.matching a.ne' d.ne b e c' f⟩
    · subst l
      have q := G.matching a.ne' d.ne' b e c' f'
      exact False.elim ((lt_trans d a).ne q.symm)
    · subst k
      have q := G.matching a.ne d.ne b e c f
      exact False.elim ((lt_trans a d).ne q)
    · subst l
      exact ⟨G.matching a.ne d.ne' b e c f',rfl⟩
  obtain ⟨rfl,rfl⟩ := sides
  rw [G.unique a.ne b e c f]

omit [LinearOrder ι] in
theorem near_of_levels (H : Geometry P) {x y : Vec ι} (hy : y ∈ carried P x)
    (f : Vec ι → ℝ) (aff : ∀ t, f (mix x y t) = f x + t*(f y-f x))
    (levels : ∀ n : ℤ, Tiled P {z | f z = n}) : Near (f x) (f y) := by
  intro n
  refine ⟨no_cross H hy f aff _ (levels n),fun h => ?_⟩
  have he : {z | -f z = -(n:ℝ)} = {z | f z = n} := by ext x; simp
  have q := no_cross H hy (fun z => -f z) (by intro t; rw [aff]; ring)
    (-(n:ℝ)) (he.symm ▸ levels n) (neg_le_neg h)
  exact neg_le_neg_iff.mp q

theorem carrier_subset (F : Frame P) (H : Geometry P) (A : AddClosed P)
    (x : Vec ι) : carried P x ⊆ Box (links P) x := by
  intro y hy
  constructor
  · intro i
    apply near_of_levels H hy (fun z => z i) (by intro t; simp [mix])
    intro n
    change Tiled P (Level i n)
    simpa [spike] using F.level A (F.intSpike A i n) i
  · intro e he
    apply near_of_levels H hy e.val (by intro t; simp [mix,Pair.val]; ring)
    intro n
    let u := spike e.i (n:ℝ)
    have hu : {u} ∈ P := F.intSpike A e.i n
    have ui : u e.i = n := by simp [u,spike]
    have uj : u e.j = 0 := by simp [u,spike,he.1.ne']
    convert he.2.2.plus (cell hu) A using 1
    ext z
    constructor
    · intro hz
      change z e.i - e.s * z e.j = n at hz
      refine ⟨z-u,?_,u,rfl,sub_add_cancel _ _⟩
      change z e.i - u e.i = e.s * (z e.j - u e.j)
      rw [ui,uj,sub_zero]; linarith
    · rintro ⟨v,hv,w,hw,rfl⟩
      change w = u at hw
      subst w
      change v e.i = e.s * v e.j at hv
      change v e.i + u e.i - e.s * (v e.j + u e.j) = n
      rw [ui,uj,hv];ring

theorem link_near (G : Grid P) {x y : Vec ι} (hy : y ∈ Box (links P) x)
    {i j : ι} (ij : i ≠ j) {s : ℝ} (h : s ≠ 0) (l : Tiled P (Link i j s)) :
    Near (x i - s*x j) (y i - s*y j) := by
  rcases lt_or_gt_of_ne ij with a|a
  · exact hy.2 ⟨i,j,s⟩ ⟨a,h,l⟩
  have sign := G.sign ij h l
  rw [swap_link sign] at l
  have p := hy.2 ⟨j,i,s⟩ ⟨a,h,l⟩
  change Near (x j - s*x i) (y j - s*y i) at p
  rcases sign with rfl|rfl
  · convert p.neg using 1 <;> ring
  · convert p using 1 <;> ring

omit [Fintype ι] [LinearOrder ι] in
theorem scaled_cut {a b c d : ℝ} (h : Near a b) (int : ∃ n : ℤ, c = n)
    (h1 : d*a ≤ d*c) : d*b ≤ d*c := by
  obtain ⟨n,rfl⟩ := int
  rcases lt_trichotomy d 0 with e|e|e
  · exact mul_le_mul_of_nonpos_left ((h n).2 (by nlinarith)) e.le
  · simp [e]
  · exact mul_le_mul_of_nonneg_left ((h n).1 ((mul_le_mul_iff_of_pos_left e).mp h1)) e.le

theorem wall_cut (G : Grid P) {a x y v : Vec ι} (ha : Tiled P (Wall a))
    (hv : v ∈ vertices P) (hy : y ∈ Box (links P) x)
    (h : lin a x ≤ lin a v) : lin a y ≤ lin a v := by
  by_cases nz : ∃ i, a i ≠ 0
  · obtain ⟨i,hi⟩ := nz
    have vi := (G.lattice v).1 hv
    by_cases two : ∃ j, i ≠ j ∧ a j ≠ 0
    · obtain ⟨j,ij,hj⟩ := two
      let s := -a j / a i
      have hs : s ≠ 0 := div_ne_zero (neg_ne_zero.mpr hj) hi
      have l : Tiled P (Link i j s) := G.pair ha ij hi
      have eq (z : Vec ι) : lin a z = a i * (z i - s*z j) := by
        unfold lin
        rw [← Finset.sum_subset (s₁ := {i,j}) (Finset.subset_univ _) (f := fun k => a k * z k)
          (by
            intro k _ hk
            simp at hk
            have zero : a k = 0 := by
              by_contra hne
              exact hk.1 (G.support_matching ha ha ij (Ne.symm hk.2) hi hj hj hne).symm
            simp [zero])]
        simp [ij,s]
        field_simp
        ring
      rw [eq,eq] at h ⊢
      apply scaled_cut (link_near G hy ij hs l) _ h
      obtain ⟨p,hp⟩ := vi i
      obtain ⟨q,hq⟩ := vi j
      rcases G.sign ij hs l with e|e
      · exact ⟨p-q,by simp [e,hp,hq]⟩
      · exact ⟨p+q,by simp [e,hp,hq]⟩
    · have eq (z : Vec ι) : lin a z = a i*z i := by
        unfold lin
        apply Finset.sum_eq_single i
        · intro j _ hji
          have e : a j = 0 := by
            by_contra ne
            exact two ⟨j,hji.symm,ne⟩
          simp [e]
        · simp
      rw [eq,eq] at h ⊢
      exact scaled_cut (hy.1 i) (vi i) h
  · push Not at nz
    simp [lin,nz]

theorem classification (F : Frame P) (H : Geometry P) :
    AddClosed P ↔ ∃ E : Set (Pair ι), Matching E ∧ P = ProductGrid E := by
  constructor
  · intro A
    have G := F.grid A
    have eq (x : Vec ι) : carried P x = Box (links P) x := by
      refine Set.Subset.antisymm (carrier_subset F H A x) ?_
      intro y hy C hC hx
      by_contra out
      obtain ⟨a,v,f,h,gt⟩ := H.separates C hC y out
      exact gt.not_ge (wall_cut G (facet_wall G H f) f.1 hy (h x hx))
    refine ⟨links P,paired G,?_⟩
    ext C
    constructor
    · intro c
      obtain ⟨x,rfl⟩ := H.realized C c
      exact ⟨x,(eq x).symm⟩
    · rintro ⟨x,rfl⟩
      rw [← eq]
      exact H.carrier x
  · rintro ⟨E,m,rfl⟩
    exact m.group.2.2

theorem automatic_negation (F : Frame P) (H : Geometry P) :
    AddClosed P ↔ GroupProperty P := by
  refine ⟨fun A => ?_,fun h => h.2.2⟩
  obtain ⟨E,m,rfl⟩ := (classification F H).mp A
  exact m.group

theorem projection_characterization (F : Frame P) (H : Geometry P) :
    GroupProperty P ↔ ∀ I ∈ P, ∀ J ∈ P, ∀ K ∈ P, Tiled P (total '' Ext I J K) :=
  (automatic_negation F H).symm.trans (projection_test F.cover F.meet)
end Minkowski
