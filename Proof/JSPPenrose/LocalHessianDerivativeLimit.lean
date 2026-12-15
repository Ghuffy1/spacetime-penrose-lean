module

public import JSPPenrose.HessianDerivativeLimit

/-!
Coordinate Hessian identities require C2 regularity only near the point
being evaluated. Convergence of the intrinsic Hessians therefore follows
when this regularity holds eventually for each fixed point.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem scalar_contDiffAt_of_contMDiffAt_two (coordinateChart : SmoothCoordinateChart M)
    (function : M → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ coordinateChart.chart.target)
    (hsmooth : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (coordinateChart.chart.symm point)) :
    ContDiffAt ℝ 2 (function ∘ coordinateChart.chart.symm) point := by
  exact (hsmooth.comp point
    ((coordinateChart.inverse_smooth.contMDiffAt
      (coordinateChart.chart.open_target.mem_nhds hpoint)).of_le (by simp))).contDiffAt

theorem coordinateVector_derivative_of_eventuallyEq (coordinateChart : SmoothCoordinateChart M)
    (index : SpatialIndex) {point : SpatialPoint}
    (hpoint : point ∈ coordinateChart.chart.target) {function : M → ℝ} {coordinateFunction : SpatialPoint → ℝ}
    (hdifferentiable : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (coordinateChart.chart.symm point))
    (hequal : (function ∘ coordinateChart.chart.symm) =ᶠ[𝓝 point] coordinateFunction) :
    mvfderiv (I := 𝓡∂ 3) function (coordinateChart.chart.symm point)
      (coordinateChart.coordinateVector index (coordinateChart.chart.symm point)) =
      partialDerivative index coordinateFunction point := by
  rw [coordinateChart.coordinateVector_derivative index hpoint hdifferentiable]
  exact congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection index))
    (hequal.fderiv_eq (𝕜 := ℝ))

theorem scalar_secondDerivative_inCoordinates_of_contMDiffAt_two
    (coordinateChart : SmoothCoordinateChart M) (function : M → ℝ)
    (i j : SpatialIndex) {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target)
    (hsmooth : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (coordinateChart.chart.symm point)) :
    mvfderiv (I := 𝓡∂ 3)
        (fun other => mvfderiv (I := 𝓡∂ 3) function other (coordinateChart.coordinateVector j other))
        (coordinateChart.chart.symm point) (coordinateChart.coordinateVector i (coordinateChart.chart.symm point)) =
      partialDerivative i (partialDerivative j (function ∘ coordinateChart.chart.symm)) point := by
  have hvector := (coordinateChart.coordinateVector_smoothAt j
    (coordinateChart.chart.map_target hpoint)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hderivative := hsmooth.mvfderiv hvector (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  apply coordinateChart.coordinateVector_derivative_of_eventuallyEq i hpoint
    (hderivative.mdifferentiableAt (by norm_num))
  have hregularNear : ∀ᶠ other in 𝓝 (coordinateChart.chart.symm point),
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function other :=
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hsmooth
  have hregularCoordinates :=
    (coordinateChart.inverse_smooth.contMDiffAt
      (coordinateChart.chart.open_target.mem_nhds hpoint)).continuousAt.eventually hregularNear
  filter_upwards [hregularCoordinates, coordinateChart.chart.open_target.mem_nhds hpoint]
    with coordinate hregular hcoordinate
  exact coordinateChart.coordinateVector_derivative j hcoordinate (hregular.mdifferentiableAt (by norm_num))

theorem hessianTensor_eq_coordinates_of_contMDiffAt_two
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M) (function : M → ℝ)
    (i j : SpatialIndex) {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target)
    (hsmooth : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (coordinateChart.chart.symm point)) :
    data.hessianTensor function (coordinateChart.chart.symm point)
        (coordinateChart.coordinateVector i (coordinateChart.chart.symm point))
        (coordinateChart.coordinateVector j (coordinateChart.chart.symm point)) =
      coordinateHessian (coordinateChart.metricInCoordinates data) (function ∘ coordinateChart.chart.symm) point i j := by
  have hvector := (coordinateChart.coordinateVector_smoothAt j
    (coordinateChart.chart.map_target hpoint)).mdifferentiableAt (by simp)
  rw [data.hessianTensor_apply_of_contMDiffAt_two hsmooth hvector,
    coordinateChart.scalar_secondDerivative_inCoordinates_of_contMDiffAt_two function i j hpoint hsmooth,
    coordinateChart.connection_coordinate_formula data i j hpoint]
  simp only [map_sum, map_smul, smul_eq_mul, coordinateHessian]
  apply congrArg (fun value => partialDerivative i (partialDerivative j (function ∘ coordinateChart.chart.symm)) point - value)
  apply Finset.sum_congr rfl
  intro a _
  rw [coordinateChart.coordinateVector_derivative a hpoint (hsmooth.mdifferentiableAt (by norm_num))]

theorem hessian_tendsto_of_eventually_contMDiffAt_two
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (sequence : ℕ → M → ℝ) (limit : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target)
    (hsequence : ∀ᶠ index in atTop,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) (coordinateChart.chart.symm point))
    (hlimit : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 limit (coordinateChart.chart.symm point))
    (hfirst : Tendsto (fun index => fderiv ℝ (sequence index ∘ coordinateChart.chart.symm) point)
      atTop (𝓝 (fderiv ℝ (limit ∘ coordinateChart.chart.symm) point)))
    (hsecond : Tendsto (fun index =>
        fderiv ℝ (fderiv ℝ (sequence index ∘ coordinateChart.chart.symm)) point) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (limit ∘ coordinateChart.chart.symm)) point))) :
    Tendsto (fun index => data.hessianTensor (sequence index) (coordinateChart.chart.symm point)) atTop
      (𝓝 (data.hessianTensor limit (coordinateChart.chart.symm point))) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  apply tendsto_bilinear_of_tendsto_basis (coordinateChart.coordinateBasis hpoint)
  intro i j
  have hpartial (a : SpatialIndex) :
      Tendsto (fun index => partialDerivative a (sequence index ∘ coordinateChart.chart.symm) point) atTop
        (𝓝 (partialDerivative a (limit ∘ coordinateChart.chart.symm) point)) := by
    have hcontinuous : Continuous (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection a)) :=
      continuous_id.clm_apply continuous_const
    exact hcontinuous.continuousAt.tendsto.comp hfirst
  have hsecondPartial : Tendsto
      (fun index => partialDerivative i (partialDerivative j (sequence index ∘ coordinateChart.chart.symm)) point)
      atTop (𝓝 (partialDerivative i (partialDerivative j (limit ∘ coordinateChart.chart.symm)) point)) := by
    have hcontinuous : Continuous (fun derivative : SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ =>
        derivative (spatialDirection i) (spatialDirection j)) :=
      (continuous_id.clm_apply continuous_const).clm_apply continuous_const
    have hlimitEq := Elliptic.secondPartial_eq_fderiv_fderiv
      (coordinateChart.scalar_contDiffAt_of_contMDiffAt_two limit hpoint hlimit) i j
    rw [hlimitEq]
    have h := hcontinuous.continuousAt.tendsto.comp hsecond
    apply h.congr'
    filter_upwards [hsequence] with index hregular
    exact (Elliptic.secondPartial_eq_fderiv_fderiv
      (coordinateChart.scalar_contDiffAt_of_contMDiffAt_two (sequence index) hpoint hregular) i j).symm
  have hcoordinates : Tendsto
      (fun index => coordinateHessian (coordinateChart.metricInCoordinates data)
        (sequence index ∘ coordinateChart.chart.symm) point i j) atTop
      (𝓝 (coordinateHessian (coordinateChart.metricInCoordinates data)
        (limit ∘ coordinateChart.chart.symm) point i j)) := by
    simp only [coordinateHessian]
    apply hsecondPartial.sub
    apply tendsto_finsetSum
    intro a _
    exact (hpartial a).const_mul _
  simp only [← coordinateChart.coordinateVector_eq_basis]
  rw [coordinateChart.hessianTensor_eq_coordinates_of_contMDiffAt_two data limit i j hpoint hlimit]
  apply hcoordinates.congr'
  filter_upwards [hsequence] with index hregular
  exact (coordinateChart.hessianTensor_eq_coordinates_of_contMDiffAt_two data (sequence index)
    i j hpoint hregular).symm

end

end JSPPenrose.SmoothCoordinateChart
