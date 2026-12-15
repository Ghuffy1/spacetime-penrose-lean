module

public import JSPPenrose.JangFluxRealization
public import JSPPenrose.FiniteScalarCalculus
public import JSPPenrose.CoordinateGreen
public import JSPPenrose.LocalCoordinateJangFlux
public import JSPPenrose.LocalNormalizedScalarEquation

/-!
Local C2 regularity suffices for the intrinsic Jang flux divergence
and for its density-weighted coordinate realization. The coordinate
viscous flux keeps the original gradient and the original volume density.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothInitialData

theorem jangWeight_contMDiffAt_one (data : SmoothInitialData M)
    {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (data.jangWeight function) point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgradient := data.gradient_contMDiffAt_one hfunction
  have hsquare : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1
      (fun other => 1 + data.metric.inner other
        (data.gradient function other) (data.gradient function other)) point :=
    contMDiffAt_const.add (hgradient.inner_bundle hgradient)
  have hpositive : 0 < 1 + data.metric.inner point
      (data.gradient function point) (data.gradient function point) :=
    add_pos_of_pos_of_nonneg zero_lt_one (data.metric_nonneg point _)
  have hroot : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 Real.sqrt
      (1 + data.metric.inner point (data.gradient function point) (data.gradient function point)) :=
    (Real.contDiffAt_sqrt hpositive.ne').contMDiffAt
  have hequal : data.jangWeight function = fun other => Real.sqrt
      (1 + data.metric.inner other (data.gradient function other) (data.gradient function other)) := by
    funext other
    rw [jangWeight, data.tangentNorm_sq]
  rw [hequal]
  exact hroot.comp point hsquare

theorem jangWeight_derivative_of_contMDiffAt_two (data : SmoothInitialData M)
    {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    (direction : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) (data.jangWeight function) point direction =
      data.hessianTensor function point direction (data.gradient function point) /
        data.jangWeight function point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgradient := (data.gradient_contMDiffAt_one hfunction).mdifferentiableAt (by norm_num)
  have hweight := (data.jangWeight_contMDiffAt_one hfunction).mdifferentiableAt (by norm_num)
  have hinner : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun other => data.metric.inner other (data.gradient function other) (data.gradient function other)) point :=
    hgradient.inner_bundle hgradient
  have hsquare := congrArg (fun derivative : SpatialTangent point →L[ℝ] ℝ => derivative direction)
    (mvfderiv_fun_mul hweight hweight)
  have hequal : (fun other => data.jangWeight function other * data.jangWeight function other) =
      (fun other => 1 + data.metric.inner other (data.gradient function other) (data.gradient function other)) := by
    funext other
    change (Real.sqrt (1 + data.tangentNorm other (data.gradient function other) ^ 2)) *
      (Real.sqrt (1 + data.tangentNorm other (data.gradient function other) ^ 2)) = _
    rw [← pow_two, Real.sq_sqrt (by positivity), data.tangentNorm_sq]
  rw [hequal, mvfderiv_fun_add mdifferentiableAt_const hinner, mvfderiv_const] at hsquare
  simp only [zero_add, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul] at hsquare
  have hmetric := data.connection_metricDerivative_zero direction hgradient hgradient
  unfold tensorDerivativeOnFields at hmetric
  rw [data.metric.symm point (data.gradient function point)
    (data.connection (data.gradient function) point direction)] at hmetric
  change mvfderiv (I := 𝓡∂ 3)
      (fun other => data.metric.inner other (data.gradient function other) (data.gradient function other))
      point direction - data.hessianTensor function point direction (data.gradient function point) -
      data.hessianTensor function point direction (data.gradient function point) = 0 at hmetric
  apply (eq_div_iff (data.jangWeight_pos function point).ne').mpr
  linarith

theorem connection_jangFlux_of_contMDiffAt_two (data : SmoothInitialData M)
    {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    (direction : SpatialTangent point) :
    data.connection (data.jangFlux function) point direction =
      (data.jangWeight function point)⁻¹ • data.connection (data.gradient function) point direction -
        ((data.jangWeight function point ^ 3)⁻¹ *
          data.hessianTensor function point direction (data.gradient function point)) •
            data.gradient function point := by
  have hweight := (data.jangWeight_contMDiffAt_one hfunction).mdifferentiableAt (by norm_num)
  have hnonzero := (data.jangWeight_pos function point).ne'
  have hconnection := congrArg (fun derivative : SpatialTangent point →L[ℝ] SpatialTangent point =>
      derivative direction)
    (data.connection.isCovariantDerivativeOnUniv.leibniz
      ((data.gradient_contMDiffAt_one hfunction).mdifferentiableAt (by norm_num)) (hweight.inv hnonzero))
  change data.connection (data.jangFlux function) point direction = _ at hconnection
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply] at hconnection
  erw [inverse_scalar_derivative hweight hnonzero direction,
    data.jangWeight_derivative_of_contMDiffAt_two hfunction direction] at hconnection
  rw [hconnection]
  have hcoefficient : -(data.jangWeight function point ^ 2)⁻¹ *
      (data.hessianTensor function point direction (data.gradient function point) /
        data.jangWeight function point) =
      -((data.jangWeight function point ^ 3)⁻¹ *
        data.hessianTensor function point direction (data.gradient function point)) := by
    field_simp [hnonzero]
  rw [hcoefficient, neg_smul, sub_eq_add_neg]
  rfl

theorem vectorDivergence_jangFlux_of_contMDiffAt_two (data : SmoothInitialData M)
    {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    data.vectorDivergence (data.jangFlux function) point = data.jangMeanCurvature function point := by
  let gradient := data.gradient function point
  let weight := data.jangWeight function point
  let covector : SpatialTangent point →L[ℝ] ℝ := (data.hessianTensor function point).flip gradient
  have hconnection : data.connection (data.jangFlux function) point =
      weight⁻¹ • data.connection (data.gradient function) point -
        (weight ^ 3)⁻¹ • covector.smulRight gradient := by
    ext direction
    simpa only [_root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply, smul_smul,
      weight, gradient, covector] using
        data.connection_jangFlux_of_contMDiffAt_two hfunction direction
  unfold vectorDivergence
  rw [hconnection]
  change LinearMap.trace ℝ (SpatialTangent point)
    (weight⁻¹ • (data.connection (data.gradient function) point).toLinearMap -
      (weight ^ 3)⁻¹ • covector.toLinearMap.smulRight gradient) = _
  rw [map_sub, map_smul, map_smul, LinearMap.trace_smulRight, data.trace_connection_gradient]
  change weight⁻¹ * data.laplacian function point - (weight ^ 3)⁻¹ *
    data.hessianTensor function point gradient gradient = _
  unfold jangMeanCurvature
  dsimp only [weight, gradient]
  ring

end SmoothInitialData

namespace SmoothCoordinateChart

private theorem jangCoordinateFlux_eq_scalarFlux
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M) (function : M → ℝ)
    (viscosity : ℝ) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (chart.chart.symm point)) :
    (fun index => chart.jangCoordinateFlux data viscosity point
      (gradient (function ∘ chart.chart.symm) point) index) =
        ((data.jangWeight function (chart.chart.symm point))⁻¹ + viscosity) •
          chart.scalarFlux data function point := by
  have hnorm := chart.gradientNorm_sq_eq_coordinate_inner_at data function hpoint hfunction
  have hweight : Jang.coefficientWeight (coordinatePrincipal (chart.metricInCoordinates data) point)
      (gradient (function ∘ chart.chart.symm) point) = data.jangWeight function (chart.chart.symm point) := by
    dsimp only [Jang.coefficientWeight, SmoothInitialData.jangWeight]
    rw [← hnorm]
  have hlinear (index : SpatialIndex) :
      (coordinatePrincipal (chart.metricInCoordinates data) point
        (gradient (function ∘ chart.chart.symm) point)) index =
          coordinateGradient (chart.metricInCoordinates data) (function ∘ chart.chart.symm) point index := by
    simp only [coordinatePrincipal, Elliptic.matrixCLM_apply, coordinateGradient, gradient_coordinate_apply]
  funext index
  change chart.volumeDensity data point *
      ((Jang.coefficientWeight (coordinatePrincipal (chart.metricInCoordinates data) point)
          (gradient (function ∘ chart.chart.symm) point))⁻¹ *
            (coordinatePrincipal (chart.metricInCoordinates data) point
              (gradient (function ∘ chart.chart.symm) point)) index +
        viscosity * (coordinatePrincipal (chart.metricInCoordinates data) point
          (gradient (function ∘ chart.chart.symm) point)) index) =
    ((data.jangWeight function (chart.chart.symm point))⁻¹ + viscosity) *
      laplacianFluxVector (chart.metricInCoordinates data) (function ∘ chart.chart.symm) point index
  simp only [hweight, hlinear, laplacianFluxVector_eq]
  dsimp only [volumeDensity]
  ring

private theorem jangCoordinateFlux_eventuallyEq_scalarFlux
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M) (function : M → ℝ)
    (viscosity : ℝ) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (chart.chart.symm point)) :
    (fun other index => chart.jangCoordinateFlux data viscosity other
      (gradient (function ∘ chart.chart.symm) other) index) =ᶠ[𝓝 point]
        (fun other => ((data.jangWeight function (chart.chart.symm other))⁻¹ + viscosity) •
          chart.scalarFlux data function other) := by
  have hregularNear : ∀ᶠ other in 𝓝 (chart.chart.symm point),
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function other :=
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hfunction
  have hinverse := chart.inverse_smooth.contMDiffAt (chart.chart.open_target.mem_nhds hpoint)
  have hregularCoordinates := hinverse.continuousAt.eventually hregularNear
  filter_upwards [hregularCoordinates, chart.chart.open_target.mem_nhds hpoint]
    with other hregular hother
  exact chart.jangCoordinateFlux_eq_scalarFlux data function viscosity hother
    (hregular.mdifferentiableAt (by norm_num))

theorem jangCoordinateFlux_contDiffAt_one_of_contMDiffAt_two
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M) (function : M → ℝ)
    (viscosity : ℝ) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (chart.chart.symm point)) :
    ContDiffAt ℝ 1 (fun other index => chart.jangCoordinateFlux data viscosity other
      (gradient (function ∘ chart.chart.symm) other) index) point := by
  have hweight := data.jangWeight_contMDiffAt_one hfunction
  have hinverse := (chart.inverse_smooth.contMDiffAt
    (chart.chart.open_target.mem_nhds hpoint)).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hfactor : ContDiffAt ℝ 1
      (fun other => (data.jangWeight function (chart.chart.symm other))⁻¹ + viscosity) point :=
    (((hweight.inv₀ (data.jangWeight_pos function (chart.chart.symm point)).ne').add
      contMDiffAt_const).comp point hinverse).contDiffAt
  exact (hfactor.smul (chart.scalarFlux_contDiffAt_one data function hpoint hfunction)).congr_of_eventuallyEq
    (chart.jangCoordinateFlux_eventuallyEq_scalarFlux data function viscosity hpoint hfunction)

theorem spatialDivergence_jangCoordinateFlux_of_contMDiffAt_two
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M) (function : M → ℝ)
    (viscosity : ℝ) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (chart.chart.symm point)) :
    spatialDivergence (fun other index => chart.jangCoordinateFlux data viscosity other
      (gradient (function ∘ chart.chart.symm) other) index) point =
        chart.volumeDensity data point *
          (data.jangMeanCurvature function (chart.chart.symm point) +
            viscosity * data.laplacian function (chart.chart.symm point)) := by
  let factor : SpatialPoint → ℝ := fun other =>
    (data.jangWeight function (chart.chart.symm other))⁻¹ + viscosity
  let intrinsicFactor : M → ℝ := fun other => (data.jangWeight function other)⁻¹ + viscosity
  have hweight := data.jangWeight_contMDiffAt_one hfunction
  have hnonzero := (data.jangWeight_pos function (chart.chart.symm point)).ne'
  have hintrinsicFactor : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 intrinsicFactor (chart.chart.symm point) :=
    (hweight.inv₀ hnonzero).add contMDiffAt_const
  have hinverse := (chart.inverse_smooth.contMDiffAt
    (chart.chart.open_target.mem_nhds hpoint)).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hfactor : ContDiffAt ℝ 1 factor point :=
    (hintrinsicFactor.comp point hinverse).contDiffAt
  have hfactorGerm : factor ∘ chart.chart =ᶠ[𝓝 (chart.chart.symm point)] intrinsicFactor := by
    filter_upwards [chart.chart.open_source.mem_nhds (chart.chart.map_target hpoint)]
      with other hother
    simp only [factor, intrinsicFactor, Function.comp_apply, chart.chart.left_inv hother]
  have hdivergence :
      spatialDivergence (fun other index => chart.jangCoordinateFlux data viscosity other
        (gradient (function ∘ chart.chart.symm) other) index) point =
          spatialDivergence (fun other => factor other • chart.scalarFlux data function other) point := by
    unfold spatialDivergence
    rw [(chart.jangCoordinateFlux_eventuallyEq_scalarFlux data function viscosity hpoint hfunction).fderiv_eq (𝕜 := ℝ)]
  rw [hdivergence, spatialDivergence_smul (hfactor.differentiableAt (by norm_num))
    ((chart.scalarFlux_contDiffAt_one data function hpoint hfunction).differentiableAt (by norm_num)),
    chart.test_scalarFlux_pairing data function factor hpoint (hfunction.mdifferentiableAt (by norm_num))
      (hfactor.differentiableAt (by norm_num)),
    chart.spatialDivergence_scalarFlux data function hpoint hfunction,
    mvfderiv_eq_of_eventuallyEq hfactorGerm]
  have hweightDifferentiable := hweight.mdifferentiableAt (by norm_num)
  dsimp only [intrinsicFactor]
  erw [mvfderiv_fun_add (hweightDifferentiable.inv hnonzero) (mdifferentiableAt_const (c := viscosity))]
  simp only [_root_.add_apply, mvfderiv_const, _root_.zero_apply, add_zero]
  erw [SmoothInitialData.inverse_scalar_derivative hweightDifferentiable hnonzero,
    data.jangWeight_derivative_of_contMDiffAt_two hfunction]
  dsimp only [factor, SmoothInitialData.jangMeanCurvature, volumeDensity]
  field_simp [hnonzero] <;> ring

end SmoothCoordinateChart

end

end JSPPenrose
