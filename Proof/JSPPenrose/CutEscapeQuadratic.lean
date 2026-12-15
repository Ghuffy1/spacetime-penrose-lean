import JSPPenrose.CutWallDomination
import JSPPenrose.QuadraticLevelExpansion

/-! At infinity the quadratic coordinate radius has positive mean curvature on every level. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ} {e : AsymptoticEnd X}
open scoped Classical
namespace Escape
open SmoothInitialData

open scoped Matrix.Norms.Elementwise
abbrev radial (e : AsymptoticEnd X) := e.toSmoothCoordinateChart.quadraticCoordinateRadius

lemma positive_tail (endChart : AsymptoticEnd X) (data : SmoothInitialData X)
    (hdecay : endChart.HasRequiredDecay data) :
    ∃ R > (0:ℝ), endChart.radius ≤ R ∧ ∀ x ∈ endChart.outerTail R,
      ∂₃ (radial endChart) x ≠ 0 ∧ 0 < data.levelMeanCurvature (radial endChart) x := by
  obtain ⟨metricRadius, hmetricRadius, hmetricEnd, hmetric⟩ :=
    endChart.exists_tail_metric_lower_bound data hdecay
  obtain ⟨herrorLimit, htensorLimit⟩ :=
    endChart.quadraticRadiusHessian_sub_metric_and_radius_tensor_tendsto_zero data hdecay
  have heventually := (herrorLimit.eventually_lt_const (show (0 : ℝ) < 1 / 144 by norm_num)).and
    (htensorLimit.eventually_lt_const (show (0 : ℝ) < 1 / 144 by norm_num))
  obtain ⟨compact, hcompact, hsmall⟩ := mem_cocompact.mp heventually
  obtain ⟨smallRadius, hsmallRadius, hnormBound⟩ := hcompact.isBounded.exists_pos_norm_le
  let radius := max metricRadius smallRadius
  have hmetricLe : metricRadius ≤ radius := le_max_left _ _
  have hsmallLe : smallRadius ≤ radius := le_max_right _ _
  refine ⟨radius, hmetricRadius.trans_le hmetricLe, hmetricEnd.trans hmetricLe, ?_⟩
  rintro _ ⟨coordinate,hcoord,rfl⟩
  have hcoordinate : radius < ‖coordinate‖ := hcoord
  have htarget : coordinate ∈ endChart.chart.target := by
    rw [endChart.chart_target]
    exact (hmetricEnd.trans hmetricLe).trans_lt hcoordinate
  have houtside : coordinate ∉ compact := fun hmem =>
    (not_le_of_gt (hsmallLe.trans_lt hcoordinate)) (hnormBound coordinate hmem)
  have hnonzero : coordinate ≠ 0 := norm_pos_iff.mp
    ((hmetricRadius.trans_le hmetricLe).trans hcoordinate)
  let chart := endChart.toSmoothCoordinateChart
  have hmetr := hmetric coordinate (hmetricLe.trans_lt hcoordinate)
  have herror : ‖coordinateHessian (chart.metricInCoordinates data) quadraticRadius coordinate -
      chart.metricInCoordinates data coordinate‖ ≤ 1 / 144 := (hsmall houtside).1.le
  have hregular := chart.quadraticCoordinateRadius_regular htarget hnonzero
  have hunit := data.unitGradient_unit hregular
  have hlaplacian := chart.quadraticCoordinateRadius_laplacian_error_le data htarget hmetr
  have hnormal := chart.norm_quadraticCoordinateRadius_hessian_error_unit_le data htarget hmetr
    (data.unitGradient chart.quadraticCoordinateRadius (chart.chart.symm coordinate)) hunit
  have hnumerator : 1 ≤ data.laplacian chart.quadraticCoordinateRadius (chart.chart.symm coordinate) -
      data.hessianTensor chart.quadraticCoordinateRadius (chart.chart.symm coordinate)
        (data.unitGradient chart.quadraticCoordinateRadius (chart.chart.symm coordinate))
        (data.unitGradient chart.quadraticCoordinateRadius (chart.chart.symm coordinate)) := by
    linarith only [herror,(abs_le.mp hlaplacian).1,(abs_le.mp hnormal).2]
  have hmagnitude := data.gradient_norm_pos hregular
  exact ⟨hregular, div_pos (lt_of_lt_of_le zero_lt_one hnumerator) hmagnitude⟩

end Escape
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
