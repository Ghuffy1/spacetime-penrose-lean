module

public import JSPPenrose.C1CoordinateWeakLimit
public import JSPPenrose.MetricWeakCoordinateModel

/-!
The actual interior metric equation supplies the local homogeneous weak
models used by the C1 maximum principle. Compact coordinate geometry
provides the elliptic extension, measurable coefficients and all bounds.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace
  Matrix.Norms.Elementwise NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem localWeakSol_congr_principal_source
    {region : Set SpatialPoint} (hregion : MeasurableSet region)
    (first second : TensorField) (source target function : SpatialPoint → ℝ)
    (derivative : SpatialIndex → SpatialPoint → ℝ)
    (hprincipal : EqOn first second region) (hsource : EqOn source target region)
    (hsolution : LocalWeakSol region first (fun _ _ => 0) (fun _ => 0)
      source function derivative) :
    LocalWeakSol region second (fun _ _ => 0) (fun _ => 0)
      target function derivative := by
  intro test htest hsupport hsubset
  have hweak := hsolution test htest hsupport hsubset
  have hprincipalIntegral (row column : SpatialIndex) :
      (∫ point in region, second point row column * derivative row point * partialD column test point) =
        ∫ point in region, first point row column * derivative row point * partialD column test point := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    rw [hprincipal hpoint]
  have hsourceIntegral : (∫ point in region, target point * test point) =
      ∫ point in region, source point * test point := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    rw [hsource hpoint]
  simpa only [zero_mul, integral_zero, Finset.sum_const_zero, add_zero,
    hprincipalIntegral, hsourceIntegral] using hweak

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem scalar_contDiffAt_of_contMDiffAt_one
    (chart : SmoothCoordinateChart M) (function : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function (chart.chart.symm point)) :
    ContDiffAt ℝ 1 (function ∘ chart.chart.symm) point := by
  have hinverse : ContMDiffAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) 1 chart.chart.symm point :=
    (chart.inverse_smooth.contMDiffAt (chart.chart.open_target.mem_nhds hpoint)).of_le (by simp)
  exact (hfunction.comp point hinverse).contDiffAt

theorem normalized_scalar_localWeakSol_on_compact_chart
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (compact region : Set SpatialPoint) (hcompact : IsCompact compact)
    (hnonempty : compact.Nonempty) (hregion : IsOpen region)
    (hsubset : region ⊆ compact) (htarget : compact ⊆ chart.chart.target)
    (function drift regularizer forcing : M → ℝ) (scale : ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (hfunction : ∀ point ∈ region,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (chart.chart.symm point))
    (hequation : ∀ point ∈ region,
      -data.laplacian function (chart.chart.symm point) =
        data.regularizedLaplacianSource function drift (fun other => scale * regularizer other)
          (fun other => scale * forcing other) (chart.chart.symm point)) :
    LocalWeakSol region (weightedInverseMetric (chart.metricInCoordinates data))
      (fun _ _ => 0) (fun _ => 0)
      (chart.scaledCoordinateSource data function drift regularizer forcing scale)
      (function ∘ chart.chart.symm) (fun direction => partialD direction (function ∘ chart.chart.symm)) := by
  obtain ⟨extension, neighborhood, ellipticity, bound, hsmooth, _, _, hneighborhood,
    _, _, hextension, _, _, _, _⟩ :=
    chart.exists_smooth_elliptic_density_extension data compact hcompact hnonempty htarget
  have hweak := chart.normalized_scalar_localWeakSol data function drift regularizer forcing scale
    hdrift hregularizer hforcing region hregion (hsubset.trans htarget)
    extension hsmooth (hextension.mono (hsubset.trans hneighborhood)) hfunction hequation
  exact localWeakSol_congr_principal_source hregion.measurableSet extension
    (weightedInverseMetric (chart.metricInCoordinates data)) _ _ _ _
    (hextension.mono (hsubset.trans hneighborhood)) (fun _ _ => rfl) hweak

theorem exists_interior_metric_weak_model
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function drift regularizer forcing : M → ℝ) (center : M)
    (hcenter : center ∈ chart.chart.source)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (houter : radius < outerRadius)
    (htarget : closedBall (chart.chart center) outerRadius ⊆ chart.chart.target)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function) (hdrift : Continuous drift)
    (hsolution : LocalWeakSol (ball (chart.chart center) radius)
      (weightedInverseMetric (chart.metricInCoordinates data)) (fun _ _ => 0) (fun _ => 0)
      (chart.scaledCoordinateSource data function drift regularizer forcing 0)
      (function ∘ chart.chart.symm) (fun direction => partialD direction (function ∘ chart.chart.symm))) :
    ∃ model : WeakComparison.LocalWeakCoordinateModel function center, model.source = 0 := by
  classical
  let base := chart.chart center
  let compact := closedBall base outerRadius
  let metric := chart.metricInCoordinates data
  let rawCoefficient := coordinatePrincipal metric
  let rawWeight := fun point => Real.sqrt (metric point).det * drift (chart.chart.symm point)
  let coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint :=
    compact.piecewise rawCoefficient (fun _ => 0)
  let weight : SpatialPoint → ℝ := compact.piecewise rawWeight (fun _ => 0)
  have hcompact : IsCompact compact := isCompact_closedBall base outerRadius
  have hnonempty : compact.Nonempty :=
    ⟨base, mem_closedBall_self (hradius.le.trans houter.le)⟩
  have hballCompact : ball base radius ⊆ compact :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall houter.le)
  have hballTarget := hballCompact.trans htarget
  have hcoordinate : ContDiffOn ℝ 1 (function ∘ chart.chart.symm) chart.chart.target := by
    intro point hpoint
    exact (chart.scalar_contDiffAt_of_contMDiffAt_one function hpoint
      hfunction.contMDiffAt).contDiffWithinAt
  have hprincipalContinuous : ContinuousOn rawCoefficient compact := by
    have hinverse : ContinuousOn (fun point => (metric point)⁻¹) compact := by
      intro point hpoint
      exact (contDiffAt_tensor_inverse (chart.metricInCoordinates_contDiffAt data (htarget hpoint))
        (chart.metricInCoordinates_posDef data (htarget hpoint)).det_pos.ne').continuousAt.continuousWithinAt
    have hmatrix : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
      (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    exact hmatrix.comp_continuousOn hinverse
  have hweightContinuous : ContinuousOn rawWeight compact := by
    apply ContinuousOn.mul
    · intro point hpoint
      exact ((contDiffAt_tensor_det (fun row column =>
        (tensorEntryMap row column).contDiff.contDiffAt.comp point
          (chart.metricInCoordinates_contDiffAt data (htarget hpoint)))).continuousAt.sqrt).continuousWithinAt
    · exact hdrift.continuousOn.comp (chart.chart.continuousOn_symm.mono htarget)
        (fun _ _ => mem_univ _)
  have hcoefficientMeasurable : Measurable coefficient :=
    hprincipalContinuous.measurable_piecewise continuousOn_const hcompact.measurableSet
  have hweightMeasurable : Measurable weight :=
    hweightContinuous.measurable_piecewise continuousOn_const hcompact.measurableSet
  obtain ⟨coefficientBound, hcoefficientBound⟩ := hcompact.exists_bound_of_continuousOn hprincipalContinuous
  obtain ⟨weightBound, hweightBound⟩ := hcompact.exists_bound_of_continuousOn hweightContinuous
  obtain ⟨ellipticity, hellipticity, helliptic⟩ :=
    chart.principal_uniformlyElliptic_on_compact data compact hcompact hnonempty htarget
  obtain ⟨extension, neighborhood, extensionEllipticity, bounds, hextensionSmooth, _, _,
    hneighborhood, _, _, hextension, _, hextensionElliptic,
    hboundsNonnegative, hbounds⟩ :=
    chart.exists_smooth_elliptic_density_extension data compact hcompact hnonempty htarget
  let operator := Elliptic.fullOpOfMatrixExtension extension hextensionSmooth extensionEllipticity
    hextensionElliptic bounds hboundsNonnegative hbounds
  have hoperator : IsLipCoeff operator.toEllipticCoeff :=
    (Elliptic.isC1Coeff_of_smooth_matrix operator.toEllipticCoeff extension rfl
      hextensionSmooth bounds hboundsNonnegative hbounds).toIsLipCoeff
  have hprincipalEq (point : SpatialPoint) (hpoint : point ∈ ball base radius) :
      coefficient point = rawCoefficient point := by
    exact piecewise_eq_of_mem compact rawCoefficient (fun _ => 0) (hballCompact hpoint)
  have hweightEq (point : SpatialPoint) (hpoint : point ∈ ball base radius) :
      weight point = rawWeight point := by
    exact piecewise_eq_of_mem compact rawWeight (fun _ => 0) (hballCompact hpoint)
  have hvector (point : SpatialPoint) :
      (WithLp.toLp 2 (fun index => partialD index (function ∘ chart.chart.symm) point) : SpatialPoint) =
        gradient (function ∘ chart.chart.symm) point := by
    ext index
    exact (gradient_coordinate_apply (function ∘ chart.chart.symm) point index).symm
  have hsourceEq : EqOn (chart.scaledCoordinateSource data function drift regularizer forcing 0)
      (fun point => weight point * Real.sqrt
        (⟪coefficient point (WithLp.toLp 2 (fun index => partialD index (function ∘ chart.chart.symm) point)),
          WithLp.toLp 2 (fun index => partialD index (function ∘ chart.chart.symm) point)⟫))
      (ball base radius) := by
    intro point hpoint
    dsimp only
    rw [chart.scaledCoordinateSource_zero data function drift regularizer forcing point,
      hprincipalEq point hpoint, hweightEq point hpoint, hvector]
    have hsquare := chart.gradientNorm_sq_eq_coordinate_inner_at data function (hballTarget hpoint)
      (hfunction.mdifferentiableAt one_ne_zero)
    rw [← hsquare, Real.sqrt_sq (data.tangentNorm_nonneg _ _)]
  have hweak : LocalWeakSol (ball base radius) operator.a operator.b operator.c
      (fun point => weight point * Real.sqrt
        (⟪coefficient point (WithLp.toLp 2 (fun index => partialD index (function ∘ chart.chart.symm) point)),
          WithLp.toLp 2 (fun index => partialD index (function ∘ chart.chart.symm) point)⟫))
      (function ∘ chart.chart.symm) (fun index => partialD index (function ∘ chart.chart.symm)) := by
    apply localWeakSol_congr_principal_source isOpen_ball.measurableSet
      (weightedInverseMetric metric) extension _ _ _ _ ?_ hsourceEq hsolution
    intro point hpoint
    exact (hextension (hneighborhood (hballCompact hpoint))).symm
  have hpartialContinuous (index : SpatialIndex) :
      ContinuousOn (partialD index (function ∘ chart.chart.symm)) compact :=
    ((hcoordinate.continuousOn_fderiv_of_isOpen chart.chart.open_target le_rfl).clm_apply
      continuousOn_const).mono htarget
  apply WeakComparison.exists_metric_local_model function center chart.chart hcenter hradius
    hballTarget operator hoperator rfl rfl coefficient weight hcoefficientMeasurable
    hweightMeasurable (hcoordinate.mono hballTarget) ellipticity
    (max 0 coefficientBound) (max 0 weightBound) hellipticity (le_max_left _ _) (le_max_left _ _)
  · intro point hpoint
    rw [hprincipalEq point hpoint]
    exact (hcoefficientBound point (hballCompact hpoint)).trans (le_max_right _ _)
  · intro point hpoint
    rw [hweightEq point hpoint]
    exact (hweightBound point (hballCompact hpoint)).trans (le_max_right _ _)
  · intro point hpoint
    rw [hprincipalEq point hpoint]
    exact helliptic.coercive point (hballCompact hpoint) _
  · exact memLp_two_of_continuousOn_compact isOpen_ball.measurableSet hcompact hballCompact
      (hcoordinate.continuousOn.mono htarget)
  · intro index
    exact memLp_two_of_continuousOn_compact isOpen_ball.measurableSet hcompact hballCompact
      (hpartialContinuous index)
  · exact hweak

end SmoothCoordinateChart

end

end JSPPenrose
