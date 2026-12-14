import Minkowski.Classification
open scoped Pointwise
namespace Minkowski
variable {ι : Type*} [Fintype ι] {P : Set (Set (Vec ι))}
def FiniteFaces (P : Set (Set (Vec ι))) := ∀ C ∈ P, {D ∈ P | D ⊆ C}.Finite

theorem one_face (H : Geometry P) (fin : FiniteFaces P)
    {S C : Set (Vec ι)} (hc : C ∈ P) (sub : S ⊆ C)
    (tile : Tiled P S) (cv : SegConvex S) (ne : S.Nonempty) : S ∈ P := by
  have finite : {D ∈ P | D ⊆ S}.Finite :=
    (fin C hc).subset (fun D hd => ⟨hd.1,hd.2.trans sub⟩)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨D,d,_,s⟩ := tile _ hx
  obtain ⟨M,⟨m,ms⟩,maximal⟩ := finite.exists_maximal ⟨D,d,s⟩
  obtain ⟨z,hz⟩ := H.realized M m
  have mz : z ∈ M := hz ▸ (show z ∈ carried P z from fun _ _ u => u)
  have sm : S ⊆ M := by
    intro y hy
    obtain ⟨N,n,p,ns⟩ := tile _ (cv _ (ms mz) _ hy (1/2) (by norm_num) (by norm_num))
    have yn := H.face C hc N n _ (sub (ms mz)) _ (sub hy) _ (by norm_num) (by norm_num) p
    have zn : z ∈ N := by
      apply H.face C hc N n _ (sub hy) _ (sub (ms mz)) (1/2) (by norm_num) (by norm_num)
      convert p using 1
      funext i
      simp [mix]
      ring
    have mn : M ⊆ N := by
      rw [← hz]
      exact fun _ hu => hu _ n zn
    exact maximal (y := N) ⟨n,ns⟩ mn yn
  rwa [Set.Subset.antisymm sm ms]

theorem sum_slice (Hmeet : Meets P) (H : Geometry P) (fin : FiniteFaces P) (A : AddClosed P)
    {I J K : Set (Vec ι)} (hi : I ∈ P) (hj : J ∈ P) (hk : K ∈ P)
    (ne : (K ∩ (I + J)).Nonempty) : K ∩ (I + J) ∈ P := by
  apply one_face H fin hk Set.inter_subset_left ((cell hk).meet (A _ hi _ hj) Hmeet) _ ne
  rintro _ ⟨hx,u,hu,v,hv,rfl⟩ _ ⟨hy,w,hw,z,hz,rfl⟩ t h l
  refine ⟨H.convex _ hk _ hx _ hy _ h l,_,H.convex _ hi _ hu _ hw _ h l,
    _,H.convex _ hj _ hv _ hz _ h l,?_⟩
  funext i
  simp [mix]
  ring

def SingleProjections (P : Set (Set (Vec ι))) :=
  ∀ I ∈ P, ∀ J ∈ P, ∀ K ∈ P, (Ext I J K).Nonempty →
    Prod.fst '' Ext I J K ∈ P ∧ Prod.snd '' Ext I J K ∈ P ∧ total '' Ext I J K ∈ P

theorem all_projections (hm : Meets P) (H : Geometry P) (fin : FiniteFaces P)
    (gp : GroupProperty P) : SingleProjections P := by
  intro I hi J hj K hk ne
  obtain ⟨a,b,c⟩ := projections I J K
  rw [a,b,c]
  refine ⟨sum_slice hm H fin gp.2.2 hk (gp.2.1 _ hj) hi ?_,
    sum_slice hm H fin gp.2.2 hk (gp.2.1 _ hi) hj ?_,
    sum_slice hm H fin gp.2.2 hi hj hk ?_⟩
  · rw [← a]; exact ne.image _
  · rw [← b]; exact ne.image _
  · rw [← c]; exact ne.image _

omit [Fintype ι] in theorem single_implies_third (h : SingleProjections P) :
    ∀ I ∈ P, ∀ J ∈ P, ∀ K ∈ P, Tiled P (total '' Ext I J K) := by
  intro I hi J hj K hk x hx
  have hh := hx; obtain ⟨p,hp,_⟩ := hh
  exact cell (h _ hi _ hj _ hk ⟨p,hp⟩).2.2 _ hx

theorem full_projection_test [LinearOrder ι] (F : Frame P) (H : Geometry P)
    (fin : FiniteFaces P) : GroupProperty P ↔ SingleProjections P :=
  ⟨all_projections F.meet H fin,fun h => (projection_characterization F H).mpr (single_implies_third h)⟩
end Minkowski
