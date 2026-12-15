import JSPPenrose.AMOuterResidual

/-! The regular part of a rotated graph is locally the unique admissible branch. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff

namespace Inverse
variable {f g : Field} {x p z y : SpatialPoint} {L : Plane} {a b r R C : ℝ}
    {U : Set SpatialPoint}

theorem admissible_lift (h : admissible L f x p a) :
    ∃ r : ℝ, 0 < r ∧ ∃ g : Field, g p = a ∧ Continuation.Branch (admissible L f x) (ball p r) g := by
  obtain ⟨g,hg,hg',he⟩ := implicit_scalar (residual_smooth h.1.1 1 L)
    (by simp [residual,line,affine_zero]) (residual_der h.1.1 1 L)
    (mul_ne_zero one_ne_zero h.1.2.1.ne')
  let u := fun z => a + g (z-p)
  have h0 : u p = a := by simp [u,hg]
  have ht : Tendsto (fun z => z - p) (𝓝 p) (𝓝 (0:SpatialPoint)) := by
    have hc : ContinuousAt (fun z => z-p) p := continuousAt_id.sub continuousAt_const
    simpa only [sub_self] using hc.tendsto
  have hu : Germ u p := by
    filter_upwards [ht.eventually hg'] with y hy
    exact contDiffAt_const.add (hy.comp y (contDiffAt_id.sub contDiffAt_const))
  have hc : ContinuousAt (fun z => affineMap x 1 L (z,u z)) p :=
    (affine_smooth _ _ _ _).continuousAt.comp (continuousAt_id.prodMk hu.smooth.continuousAt)
  have hv : good L f (affineMap x 1 L (p,u p)) := by rw [h0]; exact h.1
  have hU : ∀ᶠ z in 𝓝 p, Germ u z ∧ admissible L f x z (u z) := by
    filter_upwards [hu.near,hc.eventually hv.near,ht.eventually he] with z hz ht' hz'
    refine ⟨hz,ht',?_⟩
    have hq := residual_shift x p (z-p) L f a (g (z-p))
    rw [show p + (z-p) = z by abel,h.2,hz',zero_add] at hq
    exact hq
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨r,hr,u,h0,fun _ hz => hs hz⟩

theorem admissible_local (L : Plane) (f : Field) (x : SpatialPoint) :
    Continuation.Local (admissible L f x) := by
  refine ⟨fun _ _ h => admissible_lift h,?_⟩
  intro p a ha
  have hn := (affine_smooth x 1 L (p,a)).continuousAt.eventually ha.1.near
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
  have h1 (y : SpatialPoint) (hy : y ∈ ball p r) (b : ℝ) (hb : b ∈ ball a r) :
      good L f (affineMap x 1 L (y,b)) :=
    hs (by rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨hy,hb⟩)
  have hstrict (y : SpatialPoint) (hy : y ∈ ball p r) :
      StrictMonoOn (fun b => residual f x 1 L (y,b)) (ball a r) := by
    apply strictMonoOn_of_deriv_pos (convex_ball _ _)
    · exact fun b hb => (residual_axis (h1 y hy b hb).1).continuousAt.continuousWithinAt
    intro b hb
    have hv := h1 y hy b (interior_subset hb)
    rw [(residual_axis hv.1).deriv]
    exact hv.2.1
  filter_upwards [ball_mem_nhds (p,a,a) hr] with q hq hq' hq''
  rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff] at hq
  exact (hstrict q.1 hq.1).injOn hq.2.1 hq.2.2 (hq'.2.trans hq''.2.symm)

end Inverse

end JSPPenrose.AMOuter.Curvature
