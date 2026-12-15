module

public import JSPPenrose.ShearedScalarCoefficientData
public import JSPPenrose.ScalarSourceGeometry

/-!
Smooth fixed intrinsic coefficients give one-sided C1 source coefficients
and common compact bounds in the actual sheared chart. Derivative bounds
for ordinary derivatives are used only on the strict upper half-ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose

open NeumannReflection

theorem exists_common_upper_coordinate_source_bound
    (base : SpatialPoint) (radius : ℝ)
    (coefficient : TensorField) (weight regularizer forcing : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 coefficient (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hweight : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 weight (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hregularizer : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 regularizer (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hforcing : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 forcing (closedUpperHalfSpace (0 : SpatialIndex)) point) :
    ∃ bound ≥ (0 : ℝ), ∀ point ∈ ball base radius ∩ upperHalfSpace (0 : SpatialIndex),
      ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound ∧
      ‖fderiv ℝ coefficient point‖ ≤ bound ∧
      |weight point| ≤ bound ∧ ‖fderiv ℝ weight point‖ ≤ bound ∧
      |regularizer point| ≤ bound ∧ ‖fderiv ℝ regularizer point‖ ≤ bound ∧
      |forcing point| ≤ bound ∧ ‖fderiv ℝ forcing point‖ ≤ bound := by
  let compact := closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let upper := closedUpperHalfSpace (0 : SpatialIndex)
  have hcompact : IsCompact compact := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  let control := fun point =>
    ‖Elliptic.matrixCLM (coefficient point)‖ + ‖fderivWithin ℝ coefficient upper point‖ +
      |weight point| + ‖fderivWithin ℝ weight upper point‖ + |regularizer point| +
      ‖fderivWithin ℝ regularizer upper point‖ + |forcing point| +
      ‖fderivWithin ℝ forcing upper point‖
  have hcontrol : ContinuousOn control compact := by
    intro point hpoint
    have hoperator : ContinuousWithinAt
        (fun other => Elliptic.matrixCLM (coefficient other)) upper point :=
      RegularizedNorm.matrixOperatorMap.continuous.continuousAt.comp_continuousWithinAt
        (hcoefficient point hpoint).continuousWithinAt
    have hcoefficientDerivative := (hcoefficient point hpoint).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace 0) one_ne_zero hpoint.2
    have hweightDerivative := (hweight point hpoint).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace 0) one_ne_zero hpoint.2
    have hregularizerDerivative := (hregularizer point hpoint).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace 0) one_ne_zero hpoint.2
    have hforcingDerivative := (hforcing point hpoint).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace 0) one_ne_zero hpoint.2
    exact (((((((hoperator.norm.add hcoefficientDerivative.norm).add
      (hweight point hpoint).continuousWithinAt.abs).add hweightDerivative.norm).add
      (hregularizer point hpoint).continuousWithinAt.abs).add hregularizerDerivative.norm).add
      (hforcing point hpoint).continuousWithinAt.abs).add hforcingDerivative.norm).mono inter_subset_right
  obtain ⟨rawBound, hrawBound⟩ := hcompact.exists_bound_of_continuousOn hcontrol
  let bound := max 0 rawBound
  refine ⟨bound, le_max_left _ _, ?_⟩
  intro point hpoint
  have hcompactPoint : point ∈ compact := by
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point 0
    exact (show 0 < point 0 from hpoint.2).le
  have hraw : |control point| ≤ rawBound := by
    simpa only [Real.norm_eq_abs] using hrawBound point hcompactPoint
  have hcontrolBound : control point ≤ bound :=
    (le_abs_self _).trans (hraw.trans (le_max_right _ _))
  have hupper : upper ∈ 𝓝 point := closedUpperHalfSpace_mem_nhds 0 hpoint.2
  dsimp only [control] at hcontrolBound
  simp only [fderivWithin_of_mem_nhds hupper] at hcontrolBound
  have hn1 := norm_nonneg (Elliptic.matrixCLM (coefficient point))
  have hn2 := norm_nonneg (fderiv ℝ coefficient point)
  have hn3 := abs_nonneg (weight point)
  have hn4 := norm_nonneg (fderiv ℝ weight point)
  have hn5 := abs_nonneg (regularizer point)
  have hn6 := norm_nonneg (fderiv ℝ regularizer point)
  have hn7 := abs_nonneg (forcing point)
  have hn8 := norm_nonneg (fderiv ℝ forcing point)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only
    [hcontrolBound, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]

namespace BoundaryPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_sheared_source_coefficients_of_smooth_data
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0 (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hforward : ContDiffOn ℝ ∞ change change.source) (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hshear : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3)) (extChartAt (𝓡∂ 3) center.val).target)
    (base : SpatialPoint) (hbase : base 0 = 0) (radius : ℝ) (hradius : 0 ≤ radius)
    (hsource : closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex) ⊆ change.source)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerNonzero : ∀ point, regularizer point ≠ 0) :
    let shear := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    let parametrization := shearParametrization center shear
    let metric := BoundaryShear.pulledBackMetric 0 shear (metricInBoundaryCoordinates center data)
    let inverse := fun point => (metric point)⁻¹
    let weight := fun point => Real.sqrt (metric point).det * drift (parametrization point)
    let coordinateRegularizer := regularizer ∘ parametrization
    let coordinateForcing := fun point => Real.sqrt (metric point).det *
      (forcing (parametrization point) + data.laplacian lift (parametrization point))
    let domain := closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
    let upper := ball base radius ∩ upperHalfSpace (0 : SpatialIndex)
    ∃ ellipticity > (0 : ℝ), ∃ bound ≥ (0 : ℝ),
      ContDiffOn ℝ 1 inverse domain ∧ ContDiffOn ℝ 1 weight domain ∧
      ContDiffOn ℝ 1 coordinateRegularizer domain ∧ ContDiffOn ℝ 1 coordinateForcing domain ∧
      (∀ point ∈ domain, coordinateRegularizer point ≠ 0) ∧
      (∀ point ∈ domain, ∀ vector : SpatialPoint,
        ellipticity * ‖vector‖ ^ 2 ≤ ⟪Elliptic.matrixCLM (inverse point) vector, vector⟫) ∧
      ∀ point ∈ upper,
        ‖Elliptic.matrixCLM (inverse point)‖ ≤ bound ∧
        ‖fderiv ℝ inverse point‖ ≤ bound ∧
        |weight point| ≤ bound ∧ ‖fderiv ℝ weight point‖ ≤ bound ∧
        |coordinateRegularizer point| ≤ bound ∧ ‖fderiv ℝ coordinateRegularizer point‖ ≤ bound ∧
        |coordinateForcing point| ≤ bound ∧ ‖fderiv ℝ coordinateForcing point‖ ≤ bound := by
  let shear := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let parametrization := shearParametrization center shear
  let metric := BoundaryShear.pulledBackMetric 0 shear (metricInBoundaryCoordinates center data)
  let inverse := fun point => (metric point)⁻¹
  let weight := fun point => Real.sqrt (metric point).det * drift (parametrization point)
  let coordinateRegularizer := regularizer ∘ parametrization
  let coordinateForcing := fun point => Real.sqrt (metric point).det *
    (forcing (parametrization point) + data.laplacian lift (parametrization point))
  let domain := closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let upper := closedUpperHalfSpace (0 : SpatialIndex)
  have hdomain : IsCompact domain := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hnonempty : domain.Nonempty := by
    refine ⟨base, mem_closedBall_self hradius, ?_⟩
    change 0 ≤ base 0
    exact hbase.ge
  have hshearAt (point : SpatialPoint) (hpoint : point ∈ domain) : ContDiffAt ℝ ∞ shear point :=
    (hshear point (hsource hpoint)).contDiffAt (change.open_source.mem_nhds (hsource hpoint))
  have htarget (point : SpatialPoint) (hpoint : point ∈ domain) :
      BoundaryShear.shearMap 0 shear point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
    rw [← hformula]
    apply hmaps
    refine ⟨hsource hpoint, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hpoint.2
  have hmetric (point : SpatialPoint) (hpoint : point ∈ domain) :
      ContDiffWithinAt ℝ ∞ metric upper point := by
    have h := pulledBackBoundaryMetric_contDiffWithinAt center data shear
      (BoundaryShear.boundaryCoefficient_normal 0 _) (hshearAt point hpoint) (htarget point hpoint)
    simpa only [range_modelWithCornersEuclideanHalfSpace, upper, closedUpperHalfSpace] using h
  have hpositive (point : SpatialPoint) (hpoint : point ∈ domain) : (metric point).PosDef :=
    pulledBackBoundaryMetric_posDef center data shear (htarget point hpoint)
      (BoundaryShear.shearDerivative_injective_of_chart shear change hformula hforward hinverse
        (hsource hpoint) ((hshearAt point hpoint).differentiableAt (by simp)))
  have hscalar (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
      (point : SpatialPoint) (hpoint : point ∈ domain) :
      ContDiffWithinAt ℝ 1 (function ∘ parametrization) upper point := by
    have h := shearScalar_contDiffWithinAt_two center shear (BoundaryShear.boundaryCoefficient_normal 0 _)
      function (hshearAt point hpoint) (htarget point hpoint)
      ((hfunction.contMDiffAt (x := parametrization point)).of_le (by simp))
    have h' := h.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
    simpa only [range_modelWithCornersEuclideanHalfSpace, upper, closedUpperHalfSpace] using h'
  have hinverseMetric (point : SpatialPoint) (hpoint : point ∈ domain) :
      ContDiffWithinAt ℝ 1 inverse upper point :=
    (contDiffWithinAt_tensor_inverse (hmetric point hpoint) (hpositive point hpoint).det_pos.ne').of_le (by simp)
  have hdensity (point : SpatialPoint) (hpoint : point ∈ domain) :
      ContDiffWithinAt ℝ 1 (fun other => Real.sqrt (metric other).det) upper point := by
    have hdet := contDiffWithinAt_tensor_det (fun first second =>
      (tensorEntryMap first second).contDiff.contDiffAt.comp_contDiffWithinAt point (hmetric point hpoint))
    exact (hdet.sqrt (hpositive point hpoint).det_pos.ne').of_le (by simp)
  have hweight (point : SpatialPoint) (hpoint : point ∈ domain) :
      ContDiffWithinAt ℝ 1 weight upper point := (hdensity point hpoint).mul (hscalar drift hdrift point hpoint)
  have hregularizerCoordinate (point : SpatialPoint) (hpoint : point ∈ domain) :
      ContDiffWithinAt ℝ 1 coordinateRegularizer upper point := hscalar regularizer hregularizer point hpoint
  have hlaplacian : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.laplacian lift) :=
    fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point))
  have hforcingCoordinate (point : SpatialPoint) (hpoint : point ∈ domain) :
      ContDiffWithinAt ℝ 1 coordinateForcing upper point :=
    (hdensity point hpoint).mul ((hscalar forcing hforcing point hpoint).add
      (hscalar (data.laplacian lift) hlaplacian point hpoint))
  have hinverseContinuous : ContinuousOn inverse domain :=
    fun point hpoint => (hinverseMetric point hpoint).continuousWithinAt.mono inter_subset_right
  have hoperatorContinuous : ContinuousOn (coordinatePrincipal metric) domain :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn hinverseContinuous
  obtain ⟨ellipticity, hellipticity, helliptic⟩ := Elliptic.exists_uniformlyElliptic_on_compact
    (coordinatePrincipal metric) domain hdomain hnonempty hoperatorContinuous
    (fun point hpoint => coordinatePrincipal_symmetric (hpositive point hpoint))
    (fun point hpoint vector hvector => coordinatePrincipal_positive (hpositive point hpoint) vector hvector)
  obtain ⟨bound, hbound, hbounds⟩ := exists_common_upper_coordinate_source_bound base radius
    inverse weight coordinateRegularizer coordinateForcing hinverseMetric hweight
    hregularizerCoordinate hforcingCoordinate
  exact ⟨ellipticity, hellipticity, bound, hbound,
    (fun point hpoint => (hinverseMetric point hpoint).mono inter_subset_right),
    (fun point hpoint => (hweight point hpoint).mono inter_subset_right),
    (fun point hpoint => (hregularizerCoordinate point hpoint).mono inter_subset_right),
    (fun point hpoint => (hforcingCoordinate point hpoint).mono inter_subset_right),
    (fun point _ => hregularizerNonzero (parametrization point)), helliptic.coercive, hbounds⟩

end BoundaryPoint

end JSPPenrose
