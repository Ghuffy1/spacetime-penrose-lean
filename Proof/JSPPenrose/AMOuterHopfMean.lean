import JSPPenrose.AMOuterHopfEnergy
import JSPPenrose.RestDefiningFunction

/-! Every boundary point of the exterior support has nonnegative mean curvature in the inward orientation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

namespace Hopf

variable [SigmaCompactSpace M]

theorem strict_max (p : M) : ∃ g : M → ℝ, C∞ g ∧ g p = 0 ∧ ∀ᶠ y in 𝓝 p, y ≠ p → g y < 0 := by
  let c := extChartAt (𝓡∂ 3) p
  let u := fun a : SpatialPoint => -‖a - c p‖^2
  have hu : ContDiff ℝ ∞ u :=
    ((contDiff_id.sub contDiff_const).norm_sq (𝕜:=ℝ)).neg
  have hp : p ∈ c.source := mem_extChartAt_source _
  have hv : ∀ᶠ y in 𝓝 p, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (u ∘ c) y := by
    filter_upwards [extChartAt_source_mem_nhds' hp] with y hy
    exact hu.contMDiff.contMDiffAt.comp y
      (contMDiffAt_extChartAt' (show y ∈ (chartAt (EuclideanHalfSpace 3) p).source by
        simpa only [c,extChartAt_source] using hy))
  obtain ⟨g,hg,he⟩ := germ_extend hv
  refine ⟨g,hg,he.self_of_nhds.trans (by simp [u]),?_⟩
  filter_upwards [he,extChartAt_source_mem_nhds' hp] with y he hy h
  rw [he]
  exact neg_neg_of_pos (sq_pos_of_pos (norm_sub_pos_iff.mpr (fun h' => h (c.injOn hy hp h'))))

theorem EdgeBarrierMean {U : Set M} (h : EdgeBarrier D S U)
    (hb : p ∈ (𝓡∂ 3).boundary M) (hu : p ∈ U) (hs : p ∈ S)
    (hf : C∞ f) (hz : f p = 0) (hr : mvfderiv (I:=𝓡∂ 3) f p ≠ 0)
    (hn : ∀ᶠ y in 𝓝 p, 0 ≤ f y) : 0 ≤ D.levelMeanCurvature f p := by
  by_contra! hm
  obtain ⟨g,hg,hg0,hg'⟩ := strict_max p
  have ht : ∀ᶠ x : ℝ × M in 𝓝 (0,p), D.levelMeanCurvature (tilt f g x.1) x.2 < 0 :=
    (D.joint_levelMeanCurvature_smoothAt f g hf hg hr).continuousAt.eventually_lt_const
      (by simpa only [show (fun y => f y - (0:ℝ)*g y) = f from tilt_zero f g] using hm)
  have he : Tendsto (fun t : ℝ => (t,p)) (𝓝 0) (𝓝 (0,p)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  obtain ⟨ε,hε,hsmall⟩ := Metric.mem_nhds_iff.mp (he.eventually ((tilt_regular D hf hg hr).and ht))
  obtain ⟨t,ht,htε⟩ := exists_between hε
  obtain ⟨hr',hm'⟩ := hsmall (show t ∈ ball (0:ℝ) ε by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]; exact htε)
  apply hm'.not_ge
  apply h p hb hu hs _ (tilt_smooth hf hg t) (by simp [tilt,hz,hg0]) hr'
  filter_upwards [hn,hg'] with y hy hg _ hh
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg ht (hg hh)).trans_le hy)

end Hopf

open Robinson.Cuts

theorem obstacle_mean (e : AsymptoticEnd M) (h : Minimizer D E)
    (z : BoundaryPoint M) (hz : z.val ∈ phase D Eᶜ) (hf : BoundaryHeight D f) :
    0 ≤ D.levelMeanCurvature f z.val := by
  let : SigmaCompactSpace M := e.sigmaCompactSpace
  exact Hopf.EdgeBarrierMean (edge_exterior e h) z.property (mem_univ _) hz hf.smooth (hf.vanish z)
    (hf.regular z) (Eventually.of_forall hf.nonneg)

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
