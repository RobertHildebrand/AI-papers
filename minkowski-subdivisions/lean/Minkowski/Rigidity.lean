import Minkowski.Cells
import Mathlib.Tactic.LinearCombination

open scoped Pointwise
namespace Minkowski
variable {ι : Type*} [Fintype ι]
abbrev Vec (ι : Type*) := ι → ℝ
def Level (i : ι) (t : ℝ) : Set (Vec ι) := {x | x i = t}
def Link (i j : ι) (s : ℝ) : Set (Vec ι) := {x | x i = s * x j}
def Wall (a : Vec ι) : Set (Vec ι) := {x | ∑ i, a i * x i = 0}

/-- Normalization hypotheses. No sign, integrality or TU assumption on normals. -/
structure Grid (P : Set (Set (Vec ι))) : Prop where
  cover : Covers P
  meet : Meets P
  add : AddClosed P
  zero : ∀ i, Tiled P (Level i 0)
  lattice : ∀ x : Vec ι, {x} ∈ P ↔ ∀ i, ∃ n : ℤ, x i = n

variable {P : Set (Set (Vec ι))} (G : Grid P)
include G

omit [Fintype ι] in
theorem Grid.one (i : ι) : Tiled P (Level i 1) := by
  let u : Vec ι := fun _ => 1
  have hu : ({u} : Set (Vec ι)) ∈ P := (G.lattice u).2 (fun _ => ⟨1, by simp [u]⟩)
  convert (G.zero i).plus (cell hu) G.add using 1
  ext x
  constructor
  · intro h
    exact ⟨x-u,show x i - 1 = 0 from sub_eq_zero.mpr h,u,rfl,sub_add_cancel x u⟩
  · rintro ⟨y,(hy : y i = 0),_,rfl,rfl⟩
    change y i + 1 = 1
    simp [hy]

theorem Grid.zeros (p : ι → Prop) : Tiled P {x | ∀ i, p i → x i = 0} := by
  classical
  convert tiled_all G.meet G.cover (fun i : Subtype p => Level i.val 0)
    (fun i => G.zero i.val) using 1
  ext x
  simp [Level]

omit [Fintype ι] in
theorem Grid.isolated {S : Set (Vec ι)} (hS : Tiled P S) {x : Vec ι}
    (hx : x ∈ S) (u : ∀ y ∈ S, y = x) (i : ι) : ∃ n : ℤ, x i = n := by
  have h : S = {x} := Set.Subset.antisymm (fun y hy => u y hy) (Set.singleton_subset_iff.mpr hx)
  rw [h,point] at hS
  exact (G.lattice x).mp hS i

theorem Grid.slope_int {i j : ι} (ij : i ≠ j) {s : ℝ} (h : Tiled P (Link i j s)) :
    ∃ n : ℤ, s = n := by
  classical
  let x : Vec ι := fun k => if k = i then s else if k = j then 1 else 0
  have hz := G.zeros (fun k => k ≠ i ∧ k ≠ j)
  have H := G.isolated ((h.meet (G.one j) G.meet).meet hz G.meet) (x := x)
  have hx : x ∈ (Link i j s ∩ Level j 1) ∩ {y : Vec ι | ∀ k, k ≠ i ∧ k ≠ j → y k = 0} := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp [Link,x,Ne.symm ij]
    · simp [Level,x,Ne.symm ij]
    · intro k hk
      simp [x,hk.1,hk.2]
  have U : ∀ y ∈ (Link i j s ∩ Level j 1) ∩ {z : Vec ι | ∀ k, k ≠ i ∧ k ≠ j → z k = 0}, y = x := by
    rintro y ⟨⟨(he : y i = s*y j),(hj : y j = 1)⟩,hy⟩
    funext k
    by_cases a : k = i
    · subst k
      simp [x,he,hj]
    by_cases b : k = j
    · subst k
      simp [x,a,hj]
    simp [x,a,b,hy k ⟨a,b⟩]
  simpa [x] using H hx U i

theorem Grid.sign {i j : ι} (ij : i ≠ j) {s : ℝ} (hs : s ≠ 0)
    (h : Tiled P (Link i j s)) : s = 1 ∨ s = -1 := by
  have e : Link j i s⁻¹ = Link i j s := by
    ext x
    change x j = s⁻¹ * x i ↔ x i = s * x j
    rw [← div_eq_inv_mul,eq_div_iff hs,mul_comm,eq_comm]
  obtain ⟨m,hm⟩ := G.slope_int ij h
  obtain ⟨n,hn⟩ := G.slope_int (Ne.symm ij) (s := s⁻¹) (e.symm ▸ h : Tiled P (Link j i s⁻¹))
  have H : m*n = 1 := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_mul,Int.cast_one,← hm,← hn,mul_inv_cancel₀ hs]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one H with h1 | h1 <;> simp [hm,h1]

/-- Two distinct slopes on the same pair create a fractional vertex. -/
theorem Grid.unique {i j : ι} (ij : i ≠ j) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : Tiled P (Link i j s)) (g : Tiled P (Link i j t)) : s = t := by
  classical
  by_contra ne
  have opp : s = -t := by
    rcases G.sign ij hs h with h1|h1 <;> rcases G.sign ij ht g with h2|h2 <;> simp_all only [neg_neg,not_true_eq_false]
  let u : Vec ι := fun k => if k = j then 1 else 0
  have hu : ({u} : Set (Vec ι)) ∈ P := (G.lattice u).2 (by
    intro k
    by_cases a : k = j
    · exact ⟨1,by simp [u,a]⟩
    · exact ⟨0,by simp [u,a]⟩)
  let x : Vec ι := fun k => if k = i then s/2 else if k = j then 1/2 else 0
  have xi : x i = s/2 := by simp [x]
  have xj : x j = 1/2 := by simp [x,Ne.symm ij]
  have ui : u i = 0 := by simp [u,ij]
  have uj : u j = 1 := by simp [u]
  have H := G.isolated ((h.meet (g.plus (cell hu) G.add) G.meet).meet
    (G.zeros (fun k => k ≠ i ∧ k ≠ j)) G.meet) (x := x)
  have int : ∃ n : ℤ, x j = n := by
    apply H _ _ j
    · refine ⟨⟨?_,x-u,?_,u,rfl,sub_add_cancel _ _⟩,?_⟩
      · change x i = s*x j
        rw [xi,xj]; ring
      · change x i - u i = t*(x j - u j)
        rw [xi,xj,ui,uj,opp]; ring
      · intro k hk
        simp [x,hk.1,hk.2]
    · rintro y ⟨⟨(hy : y i = s*y j),z,(hz : z i = t*z j),w,hw,eq⟩,zero⟩
      change w = u at hw
      subst w
      have yi : z i + u i = y i := congrFun eq i
      have yj : z j + u j = y j := congrFun eq j
      have q : y j = 1/2 := by
        apply mul_left_cancel₀ ht
        rw [opp] at hy
        rw [ui] at yi
        rw [uj] at yj
        linear_combination (yi - hz + hy - t*yj) / 2
      funext k
      by_cases a : k = i
      · subst k
        rw [xi,hy,q]; ring
      by_cases b : k = j
      · subst k
        exact q.trans xj.symm
      simp [x,a,b,zero k ⟨a,b⟩]
  obtain ⟨n,hn⟩ := int
  have p : 0 < n := by exact_mod_cast (show (0:ℝ) < (n:ℝ) by linarith)
  have q : n < 1 := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
  omega

/-- Eliminate a shared coordinate in two ways. The results have opposite slopes. -/
theorem Grid.matching {i j k : ι} (ij : i ≠ j) (jk : j ≠ k) {s t : ℝ}
    (hs : s ≠ 0) (ht : t ≠ 0) (h : Tiled P (Link i j s))
    (g : Tiled P (Link j k t)) : i = k := by
  classical
  by_contra ik
  let A : Set (Vec ι) := {x | ∀ l, l ≠ j → x l = 0}
  have ha : Tiled P A := G.zeros (· ≠ j)
  have hp : Tiled P (Link i k (s*t)) := by
    convert (h.meet g G.meet).plus ha G.add using 1
    ext x
    constructor
    · intro hx
      change x i = s*t*x k at hx
      let y : Vec ι := fun l => if l = j then t*x k else x l
      refine ⟨y,⟨?_,?_⟩,x-y,?_,add_sub_cancel _ _⟩
      · simp [Link,y,ij,hx,mul_assoc]
      · simp [Link,y,Ne.symm jk]
      · intro l hl
        simp [y,hl]
    · rintro ⟨u,⟨(p : u i = s*u j),(q : u j = t*u k)⟩,v,hv,rfl⟩
      change u i + v i = s*t*(u k + v k)
      simp [p,q,hv i ij,hv k (Ne.symm jk),mul_assoc]
  have hn : Tiled P (Link i k (-(s*t))) := by
    convert ((h.meet (G.zero k) G.meet).plus
      (g.meet (G.zero i) G.meet) G.add |>.meet (G.zero j) G.meet).plus ha G.add using 1
    ext x
    constructor
    · intro hx
      change x i = -(s*t)*x k at hx
      let y : Vec ι := fun l => if l = j then 0 else x l
      let v : Vec ι := fun l => if l = j then t*x k else if l = k then x k else 0
      refine ⟨y,⟨⟨y-v,⟨?_,?_⟩,v,⟨?_,?_⟩,sub_add_cancel _ _⟩,?_⟩,x-y,?_,add_sub_cancel _ _⟩
      · simp [Link,y,v,ij,ik,hx,mul_assoc]
      · simp [Level,y,v,Ne.symm jk]
      · simp [Link,v,Ne.symm jk]
      · simp [Level,v,ij,ik]
      · simp [Level,y]
      · intro l hl
        simp [y,hl]
    · rintro ⟨_,⟨⟨u,⟨(p : u i = s*u j),(uk : u k = 0)⟩,v,
          ⟨(q : v j = t*v k),(vi : v i = 0)⟩,rfl⟩,hj⟩,w,hw,rfl⟩
      change u j + v j = 0 at hj
      change u i + v i + w i = -(s*t)*(u k + v k + w k)
      rw [p,eq_neg_of_add_eq_zero_left hj,q,vi,uk,hw i ij,hw k (Ne.symm jk)]
      ring
  have e := G.unique ik (mul_ne_zero hs ht) (neg_ne_zero.mpr (mul_ne_zero hs ht)) hp hn
  exact mul_ne_zero hs ht (by linarith)

/-- Restrict any cellular central hyperplane to two nonzero coefficients. -/
theorem Grid.pair {a : Vec ι} (ha : Tiled P (Wall a)) {i j : ι}
    (ij : i ≠ j) (hi : a i ≠ 0) : Tiled P (Link i j (-a j/a i)) := by
  classical
  have calc2 (x : Vec ι) (hx : ∀ l, l ≠ i ∧ l ≠ j → x l = 0) :
      (∑ l, a l * x l) = a i * x i + a j * x j := by
    rw [← Finset.sum_subset (s₁ := {i,j}) (Finset.subset_univ _) (f := fun l => a l * x l)
      (by intro l _ hl; simp at hl; simp [hx l hl])]
    simp [ij]
  convert (ha.meet (G.zeros (fun l => l ≠ i ∧ l ≠ j)) G.meet).plus
    ((G.zero i).meet (G.zero j) G.meet) G.add using 1
  ext x
  constructor
  · intro hx
    change x i = -a j/a i*x j at hx
    let y : Vec ι := fun l => if l = i ∨ l = j then x l else 0
    have hy : ∀ l, l ≠ i ∧ l ≠ j → y l = 0 := by
      intro l hl
      simp [y,hl.1,hl.2]
    refine ⟨y,⟨?_,hy⟩,x-y,⟨?_,?_⟩,add_sub_cancel _ _⟩
    · change ∑ l, a l * y l = 0
      rw [calc2 y hy]
      simp [y,hx]
      field_simp
      ring
    · simp [Level,y]
    · simp [Level,y]
  · rintro ⟨u,⟨hu,hz⟩,v,⟨(vi : v i = 0),(vj : v j = 0)⟩,rfl⟩
    change ∑ l, a l * u l = 0 at hu
    rw [calc2 u hz] at hu
    change u i + v i = -a j/a i*(u j + v j)
    rw [vi,vj,add_zero,add_zero]
    field_simp
    nlinarith

theorem Grid.support_matching {a b : Vec ι} (ha : Tiled P (Wall a)) (hb : Tiled P (Wall b))
    {i j k : ι} (ij : i ≠ j) (jk : j ≠ k)
    (ai : a i ≠ 0) (aj : a j ≠ 0) (bj : b j ≠ 0) (bk : b k ≠ 0) : i = k :=
  G.matching ij jk (div_ne_zero (neg_ne_zero.mpr aj) ai) (div_ne_zero (neg_ne_zero.mpr bk) bj)
    (G.pair ha ij ai) (G.pair hb jk bj)

end Minkowski
