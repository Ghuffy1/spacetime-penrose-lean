module

public import JSPPenrose.CompactMetricComparison

/-!
Metrics agreeing at a point have a prescribed relative quadratic lower
bound on a neighborhood. The proof controls their tensor difference in
one bundle chart and retains every tangent direction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped Bundle ContDiff Manifold RealInnerProductSpace Topology

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem eventually_metric_ge_of_eq
    (first reference : SmoothInitialData M) (base : M)
    (hequal : first.metric.inner base = reference.metric.inner base)
    (factor : ℝ) (hfactor : factor < 1) :
    ∀ᶠ point in 𝓝 base, ∀ vector : SpatialTangent point,
      factor * reference.metric.inner point vector vector ≤ first.metric.inner point vector vector := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨reference.metric.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨reference.metric.inner, reference.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  let chart := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
  let coordinates := fun point : M => ContinuousLinearMap.inCoordinates
    SpatialPoint (SpatialTangent : M → Type _)
    (SpatialPoint →L[ℝ] ℝ) (fun point : M => SpatialTangent point →L[ℝ] ℝ)
    base point base point (first.metric.inner point - reference.metric.inner point)
  have hdifference := first.metric.contMDiff.sub_section reference.metric.contMDiff
  have hcoordinates : ContinuousAt coordinates base := by
    have h := hdifference.continuous.continuousAt (x := base)
    simp only [continuousAt_hom_bundle] at h
    exact h.2
  have hzero : coordinates base = 0 := by
    ext firstVector secondVector
    change coordinates base firstVector secondVector = 0
    dsimp only [coordinates]
    rw [inCoordinates_apply_eq₂ (mem_baseSet_trivializationAt' base)
      (mem_baseSet_trivializationAt' base) (Set.mem_univ _)]
    simp only [ContinuousLinearMap.sub_apply]
    rw [hequal, sub_self, map_zero]
  obtain ⟨chartBound, hchartBound, hchart⟩ :=
    eventually_norm_trivializationAt_lt SpatialPoint (SpatialTangent : M → Type _) base
  let error := (1 - factor) / (chartBound ^ 2 + 1)
  have herror : 0 < error := div_pos (sub_pos.mpr hfactor) (by positivity)
  have hsmall : error * chartBound ^ 2 ≤ 1 - factor := by
    have hbound : chartBound ^ 2 ≤ chartBound ^ 2 + 1 := by linarith
    have h := mul_le_mul_of_nonneg_left hbound herror.le
    have hidentity : error * (chartBound ^ 2 + 1) = 1 - factor := by
      dsimp only [error]
      exact div_mul_cancel₀ _ (by positivity)
    rwa [hidentity] at h
  have hcoefficients : ∀ᶠ point in 𝓝 base, ‖coordinates point‖ < error := by
    have hbaseError : ‖coordinates base‖ ∈ Iio error := by
      change ‖coordinates base‖ < error
      rw [hzero, norm_zero]
      exact herror
    exact hcoordinates.norm.tendsto.eventually (isOpen_Iio.mem_nhds hbaseError)
  filter_upwards [hcoefficients, hchart,
    chart.open_baseSet.mem_nhds (mem_baseSet_trivializationAt' base)]
    with point hcoefficient hchartPoint hpoint
  intro vector
  let coordinateVector := chart.continuousLinearMapAt ℝ point vector
  have hdifferenceValue : first.metric.inner point vector vector - reference.metric.inner point vector vector =
      coordinates point coordinateVector coordinateVector := by
    rw [inCoordinates_apply_eq₂ hpoint hpoint (Set.mem_univ _)]
    change first.metric.inner point vector vector - reference.metric.inner point vector vector =
      (Bundle.Trivial.trivialization M ℝ).linearMapAt ℝ point
        (first.metric.inner point
          (chart.symm point (chart.linearMapAt ℝ point vector))
          (chart.symm point (chart.linearMapAt ℝ point vector)) -
        reference.metric.inner point
          (chart.symm point (chart.linearMapAt ℝ point vector))
          (chart.symm point (chart.linearMapAt ℝ point vector)))
    rw [Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply,
      chart.symm_linearMapAt (R := ℝ) hpoint vector]
  have hcoordinateNorm : ‖coordinateVector‖ ≤ chartBound * ‖vector‖ :=
    (chart.continuousLinearMapAt ℝ point).le_of_opNorm_le hchartPoint.le vector
  have habsolute : |first.metric.inner point vector vector - reference.metric.inner point vector vector| ≤
      error * chartBound ^ 2 * reference.metric.inner point vector vector := by
    rw [hdifferenceValue]
    calc
      |coordinates point coordinateVector coordinateVector| ≤
          ‖coordinates point‖ * ‖coordinateVector‖ * ‖coordinateVector‖ := by
            simpa only [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm₂
              (coordinates point) coordinateVector coordinateVector
      _ ≤ error * (chartBound * ‖vector‖) * (chartBound * ‖vector‖) := by gcongr
      _ = error * chartBound ^ 2 * reference.metric.inner point vector vector := by
        change _ = error * chartBound ^ 2 * inner ℝ vector vector
        rw [real_inner_self_eq_norm_sq]
        ring
  have hquadratic : 0 ≤ reference.metric.inner point vector vector := reference.metric_nonneg point vector
  have hsmallQuadratic := mul_le_mul_of_nonneg_right hsmall hquadratic
  have hnegative := (neg_le_abs (first.metric.inner point vector vector -
    reference.metric.inner point vector vector)).trans habsolute
  linarith

end

end JSPPenrose.SmoothInitialData
