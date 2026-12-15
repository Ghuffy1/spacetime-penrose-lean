import JSPPenrose.AMOuterBranchGlue

/-! A scalar implicit graph extending in a compact regular part continues to a larger ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff

namespace Continuation
variable {R : Relation} {g h : Field} {p x y : SpatialPoint} {r s t a b : ℝ}
    {U V : Set SpatialPoint}

def KeepsInside (R : Relation) (r : ℝ) (g : Field) : Prop :=
  ∃ K : Set Tube, IsCompact K ∧ (∀ q ∈ K, R q.1 q.2) ∧
    ∀ x ∈ ball (0:SpatialPoint) r, (x,g x) ∈ K

theorem KeepsInside.above (h : KeepsInside R r g) (hr : 0 < r)
    (hx : x ∈ closedBall (0:SpatialPoint) r) :
    ∃ b, R x b ∧ (x,b) ∈ closure ((fun p : SpatialPoint => (p,g p)) '' ball 0 r) := by
  obtain ⟨K,hK,hR,hg⟩ := h
  let S := closure ((fun p : SpatialPoint => (p,g p)) '' ball 0 r)
  have hk : S ⊆ K := closure_minimal (image_subset_iff.mpr (fun _ hy => hg _ hy)) hK.isClosed
  have hC := hK.of_isClosed_subset isClosed_closure hk
  have hu : ball (0:SpatialPoint) r ⊆ Prod.fst '' S :=
    fun y hy => ⟨(y,g y),subset_closure (mem_image_of_mem _ hy),rfl⟩
  rw [← closure_ball _ hr.ne'] at hx
  obtain ⟨⟨y,b⟩,hy,he⟩ := closure_minimal hu (hC.image continuous_fst).isClosed hx
  change y = x at he
  subst y
  exact ⟨b,hR _ (hk hy),hy⟩

theorem Local.extension_at (A : Local R) (hr : 0 < r)
    (hg : Branch R (ball 0 r) g) (hk : KeepsInside R r g)
    (x) (hx : x ∈ closedBall (0:SpatialPoint) r) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : Field,
      Branch R (ball x s) u ∧ EqOn u g (ball x s ∩ ball 0 r) := by
  obtain ⟨b,hb,hc⟩ := hk.above hr hx
  obtain ⟨s,hs,u,hu,h⟩ := A.lift _ _ hb
  have hr' : x ∈ ball x s := mem_ball_self hs
  have hcont : ContinuousAt (fun p : Tube => (p.1,u p.1,p.2)) (x,b) :=
    continuousAt_fst.prodMk (((h _ hr').1.smooth.continuousAt.comp continuousAt_fst).prodMk
      continuousAt_snd)
  have ht : Tendsto (fun p : Tube => (p.1,u p.1,p.2)) (𝓝 (x,b)) (𝓝 (x,b,b)) := by
    simpa only [hu] using hcont.tendsto
  have hp : ContinuousAt (Prod.fst : Tube → SpatialPoint) (x,b) := continuousAt_fst
  have hne := inter_mem (hp.preimage_mem_nhds (isOpen_ball.mem_nhds hr')) (ht.eventually (A.unique _ _ hb))
  obtain ⟨_,⟨hy,hye⟩,y,hy',rfl⟩ := mem_closure_iff_nhds.mp hc _ hne
  exact ⟨s,hs,u,h,A.overlap h hg (p:=y) ⟨hy,hy'⟩ (hye (h _ hy).2 (hg y hy').2)⟩

theorem Local.extend (A : Local R) (hr : 0 < r)
    (hg : Branch R (ball 0 r) g) (hk : KeepsInside R r g) :
    ∃ t > r, ∃ h : Field, Branch R (ball 0 t) h ∧ h 0 = g 0 := by
  obtain ⟨V,hV,hsub,u,hu,he⟩ := A.glue_rim hr (A.extension_at hr hg hk)
  obtain ⟨ε,hε,hε'⟩ := (isCompact_closedBall (0:SpatialPoint) r).exists_thickening_subset_open hV hsub
  rw [thickening_closedBall hε hr.le] at hε'
  exact ⟨ε+r,by linarith,u,hu.mono hε',he (mem_ball_self hr)⟩

end Continuation

end JSPPenrose.AMOuter.Curvature
