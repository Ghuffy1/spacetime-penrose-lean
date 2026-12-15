module

public import JSPPenrose.MomentumFlux

/-!
Integrability of each coordinate component of the actual momentum constraint.
The comparison uses the original metric norm of the momentum covector.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_radius_metric_norm_bound (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ radius > (0 : ℝ), ∀ x : SpatialPoint, radius < ‖x‖ →
      ‖endChart.metricInCoordinates data x‖ ≤ 2 := by
  have heventually : ∀ᶠ x in cocompact SpatialPoint,
      ‖endChart.metricInCoordinates data x‖ < 2 :=
    (endChart.metricInCoordinates_tendsto_one data hdecay).norm.eventually_lt_const (by norm_num)
  obtain ⟨K, hK, hproperty⟩ := mem_cocompact.mp heventually
  obtain ⟨radius, hradius, hbound⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨radius, hradius, ?_⟩
  intro x hx
  exact (hproperty (fun h => (not_le_of_gt hx) (hbound x h))).le

theorem coordinateVector_norm_le_two (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ endChart.chart.target)
    (hmetric : ‖endChart.metricInCoordinates data x‖ ≤ 2) (i : SpatialIndex) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    ‖endChart.coordinateVector i (endChart.chart.symm x)‖ ≤ 2 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hgram := congrArg (fun matrix : CovariantTensor => matrix i i)
    (endChart.gram_coordinateBasis data hx)
  have hnorm : ‖endChart.coordinateVector i (endChart.chart.symm x)‖ ^ 2 =
      endChart.metricInCoordinates data x i i := by
    rw [endChart.coordinateVector_eq_basis i hx]
    simpa only [Matrix.gram_apply, real_inner_self_eq_norm_sq] using hgram
  have hentry : endChart.metricInCoordinates data x i i ≤ 2 := by
    apply (le_abs_self _).trans
    exact (by simpa only [Real.norm_eq_abs] using
      (Matrix.norm_apply_le_norm (endChart.metricInCoordinates data x)).trans hmetric)
  nlinarith [sq_nonneg (‖endChart.coordinateVector i (endChart.chart.symm x)‖ - 1)]

theorem norm_momentumDensity_le_intrinsic (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ endChart.chart.target)
    (hmetric : ‖endChart.metricInCoordinates data x‖ ≤ 2) (i : SpatialIndex) :
    ‖momentumDensity (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) x i‖ ≤
      2 * data.intrinsicMomentumNorm (endChart.chart.symm x) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  rw [← endChart.momentumCovector_eq_coordinates data i hx]
  calc
    _ ≤ ‖data.momentumCovector (endChart.chart.symm x)‖ *
        ‖endChart.coordinateVector i (endChart.chart.symm x)‖ :=
      (data.momentumCovector (endChart.chart.symm x)).le_opNorm _
    _ ≤ ‖data.momentumCovector (endChart.chart.symm x)‖ * 2 :=
      mul_le_mul_of_nonneg_left (endChart.coordinateVector_norm_le_two data hx hmetric i)
        (ContinuousLinearMap.opNorm_nonneg _)
    _ = _ := by
      rw [data.intrinsicMomentumNorm_eq_dualNorm]
      ring

variable [T2Space M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem exists_radius_momentumDensity_integrable (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (hconstraints : data.HasIntegrableConstraints) :
    ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧ ∀ i : SpatialIndex,
      IntegrableOn (fun x => momentumDensity (endChart.metricInCoordinates data)
        (endChart.tensorInCoordinates data) x i)
        {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) := by
  obtain ⟨r₁, hr₁, hmetric⟩ := endChart.exists_radius_metric_norm_bound data hdecay
  obtain ⟨r₂, _, hiff⟩ := endChart.exists_radius_integrableOn_iff data hdecay (F := ℝ)
  let radius := max r₁ (max r₂ endChart.radius)
  have hr₁R : r₁ ≤ radius := le_max_left _ _
  have hr₂R : r₂ ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hrend : endChart.radius ≤ radius := (le_max_right _ _).trans (le_max_right _ _)
  have htarget : {x : SpatialPoint | radius < ‖x‖} ⊆ endChart.chart.target := by
    intro x hx
    rw [endChart.chart_target]
    exact hrend.trans_lt hx
  have hs : MeasurableSet {x : SpatialPoint | radius < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hcompose := endChart.integrable_comp_inverseChart data
    data.intrinsicMomentumNorm_continuous hconstraints.2
  have hpullback : IntegrableOn (data.intrinsicMomentumNorm ∘ endChart.chart.symm)
      {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) :=
    ((hiff _).mp hcompose.integrableOn).mono_set (fun x hx => hr₂R.trans_lt hx)
  refine ⟨radius, hr₁.trans_le hr₁R, hrend, ?_⟩
  intro i
  have hcont : ContinuousOn (fun x => momentumDensity (endChart.metricInCoordinates data)
      (endChart.tensorInCoordinates data) x i) {x : SpatialPoint | radius < ‖x‖} := by
    intro x hx
    exact (contDiffAt_momentumDensity (endChart.metricInCoordinates_contDiffAt data (htarget hx))
      (endChart.tensorInCoordinates_contDiffAt data (htarget hx))
      (endChart.metricInCoordinates_posDef data (htarget hx)).det_pos.ne' i).continuousAt.continuousWithinAt
  apply (hpullback.const_mul 2).mono' (hcont.aestronglyMeasurable hs)
  apply ae_restrict_of_forall_mem hs
  intro x hx
  exact endChart.norm_momentumDensity_le_intrinsic data (htarget hx)
    (hmetric x (hr₁R.trans_lt hx)) i

end

end JSPPenrose.AsymptoticEnd
