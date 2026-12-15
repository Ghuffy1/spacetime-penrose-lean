module

public import JSPPenrose.LocalSemilinearInteriorSmoothness
public import JSPPenrose.IntrinsicBoundaryReflectedSource
public import JSPPenrose.BoundaryScalarBootstrapData
public import JSPPenrose.SemilinearBoundarySmoothness
public import JSPPenrose.ShiftedHalfBallSourceH2

/-!
The same global C2 scalar satisfying the actual local weak equations is
smooth. Interior regularity uses the local semilinear bootstrap. At the
physical boundary the fixed lift gives an even reflected equation, and
the one-sided bootstrap returns a representative that agrees with the
original scalar by continuity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold NNReal ENNReal
  RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

private theorem interior_smooth_of_C2_local_equation
    (data : SmoothInitialData M) (function drift regularizer forcing : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (hweak : LocalScalarWeakEquations data function drift regularizer forcing)
    (point : M) (hinterior : (𝓡∂ 3).IsInteriorPoint point) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function point := by
  obtain ⟨chart, hsource, radius, hradius, htarget, hequation⟩ :=
    hweak.interior_equation point hinterior
  let base := chart.chart point
  let metric := chart.metricInCoordinates data
  let principal := weightedInverseMetric metric
  let coefficient : TensorField := fun coordinate => (metric coordinate)⁻¹
  let density := chart.volumeDensity data
  let weight := fun coordinate => density coordinate * drift (chart.chart.symm coordinate)
  let reg := regularizer ∘ chart.chart.symm
  let force := fun coordinate => density coordinate * forcing (chart.chart.symm coordinate)
  let scalar := function ∘ chart.chart.symm
  have htargetBall : ball base radius ⊆ chart.chart.target := ball_subset_closedBall.trans htarget
  have hmetric (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ ball base radius) :
      ContDiffAt ℝ ∞ metric coordinate := chart.metricInCoordinates_contDiffAt data (htargetBall hcoordinate)
  have hpositive (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ ball base radius) :
      (metric coordinate).PosDef := chart.metricInCoordinates_posDef data (htargetBall hcoordinate)
  have hinverse (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ ball base radius) :
      ContDiffAt ℝ ∞ coefficient coordinate :=
    contDiffAt_tensor_inverse (hmetric coordinate hcoordinate) (hpositive coordinate hcoordinate).det_pos.ne'
  have hprincipal (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ ball base radius) :
      ContDiffAt ℝ ∞ principal coordinate :=
    weightedInverseMetric_contDiffAt (hmetric coordinate hcoordinate) (hpositive coordinate hcoordinate).det_pos
  have hdensity (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ ball base radius) :
      ContDiffAt ℝ ∞ density coordinate := chart.volumeDensity_contDiffAt data (htargetBall hcoordinate)
  have hmatrix (coordinate : SpatialPoint) : Elliptic.matrixCLM (principal coordinate) =
      density coordinate • coordinatePrincipal metric coordinate := by
    simp only [principal, weightedInverseMetric, density, SmoothCoordinateChart.volumeDensity,
      coordinatePrincipal, Elliptic.matrixCLM, map_smul, metric]
  have hsymmetric (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ ball base radius) :
      (Elliptic.matrixCLM (principal coordinate) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric := by
    rw [hmatrix]
    change (density coordinate • (coordinatePrincipal metric coordinate : SpatialPoint →ₗ[ℝ] SpatialPoint)).IsSymmetric
    exact LinearMap.IsSymmetric.smul (by simp) (coordinatePrincipal_symmetric (hpositive coordinate hcoordinate))
  have helliptic (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ ball base radius)
      (vector : SpatialPoint) (hvector : vector ≠ 0) :
      0 < ⟪Elliptic.matrixCLM (principal coordinate) vector, vector⟫ := by
    rw [hmatrix]
    simp only [smul_apply, real_inner_smul_left]
    exact mul_pos (chart.volumeDensity_pos data (htargetBall hcoordinate))
      (coordinatePrincipal_positive (hpositive coordinate hcoordinate) vector hvector)
  have hcoercive (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ ball base radius)
      (vector : SpatialPoint) : 0 ≤ ⟪Elliptic.matrixCLM (coefficient coordinate) vector, vector⟫ := by
    by_cases hzero : vector = 0
    · simp [hzero]
    · exact (coordinatePrincipal_positive (hpositive coordinate hcoordinate) vector hzero).le
  have hscalar : ContDiffOn ℝ 2 scalar (ball base radius) := fun coordinate hcoordinate =>
    (chart.scalar_contDiffAt_of_contMDiffAt_two function (htargetBall hcoordinate)
      hfunction.contMDiffAt).contDiffWithinAt
  have hvector (coordinate : SpatialPoint) :
      (WithLp.toLp 2 (fun direction => partialD direction scalar coordinate) : SpatialPoint) =
        gradient scalar coordinate := by
    ext direction
    exact (gradient_coordinate_apply scalar coordinate direction).symm
  have hsourceEq (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ ball base radius) :
      Real.sqrt (metric coordinate).det *
        data.regularizedLaplacianSource function drift regularizer forcing (chart.chart.symm coordinate) =
      weight coordinate * RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient coordinate))
        (WithLp.toLp 2 (fun direction => partialD direction scalar coordinate) + (0 : SpatialPoint))
        (reg coordinate) + force coordinate := by
    have h := chart.scaledCoordinateSource_eq_weightedCoordinateSource data function drift regularizer forcing 1
      (htargetBall hcoordinate) (hfunction.mdifferentiableAt (by norm_num))
    rw [hvector coordinate, add_zero]
    simpa only [SmoothCoordinateChart.scaledCoordinateSource, RegularizedNorm.weightedCoordinateSource,
      one_mul, metric, coefficient, weight, density,
      SmoothCoordinateChart.volumeDensity, reg, force, scalar] using h
  have hlocal : LocalWeakSol (ball base radius) principal (fun _ _ => 0) (fun _ => 0)
      (fun coordinate => weight coordinate * RegularizedNorm.metricValue
        (Elliptic.matrixCLM (coefficient coordinate))
        (WithLp.toLp 2 (fun direction => partialD direction scalar coordinate) + (0 : SpatialPoint))
        (reg coordinate) + force coordinate) scalar (fun direction => partialD direction scalar) :=
    localWeakSol_congr_principal_source isOpen_ball.measurableSet principal principal _ _ scalar _
      (fun _ _ => rfl) hsourceEq hequation
  have hsmooth : ContDiffOn ℝ ∞ scalar (ball base (radius / 2)) :=
    InteriorSobolevAlgebra.contDiffOn_infty_of_local_C2_regularized_solution
      principal coefficient weight reg force scalar (fun _ => 0) base (half_pos hradius) (half_lt_self hradius)
      hprincipal hsymmetric helliptic hinverse
      (fun coordinate hcoordinate => (hdensity coordinate hcoordinate).mul
        (chart.scalar_contDiffAt drift hdrift (htargetBall hcoordinate)))
      (fun coordinate hcoordinate => chart.scalar_contDiffAt regularizer hregularizer (htargetBall hcoordinate))
      (fun coordinate hcoordinate => (hdensity coordinate hcoordinate).mul
        (chart.scalar_contDiffAt forcing hforcing (htargetBall hcoordinate)))
      (fun _ _ => contDiffAt_const) hscalar hcoercive
      (fun coordinate _ => (hregularizerPositive (chart.chart.symm coordinate)).ne') hlocal
  have hcoordinate := hsmooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (half_pos hradius)))
  have hchart : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ chart.chart point :=
    chart.chart_smooth.contMDiffAt (chart.chart.open_source.mem_nhds hsource)
  have hcomposition := hcoordinate.contMDiffAt.comp point hchart
  apply hcomposition.congr_of_eventuallyEq
  filter_upwards [chart.chart.open_source.mem_nhds hsource] with other hother
  change function other = function (chart.chart.symm (chart.chart other))
  rw [chart.chart.left_inv hother]

private theorem boundary_smooth_of_C2_local_equation
    (data : SmoothInitialData M) (function drift regularizer forcing lift : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1)
    (hweak : LocalScalarWeakEquations data function drift regularizer forcing)
    (center : BoundaryPoint M) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function center.val := by
  classical
  obtain ⟨patch, hcenter, residualRadius, hresidualPositive, _htarget, hraw⟩ :=
    hweak.boundary_equation center
  let unit := min residualRadius patch.radius / 32
  have hunit : 0 < unit := div_pos (lt_min hresidualPositive patch.radius_pos) (by norm_num)
  have hunitResidual : 32 * unit ≤ residualRadius := by
    dsimp only [unit]
    linarith [min_le_left residualRadius patch.radius]
  have hunitPatch : 32 * unit ≤ patch.radius := by
    dsimp only [unit]
    linarith [min_le_right residualRadius patch.radius]
  have houterPatch : 8 * unit < patch.radius := by linarith
  let compact := closedBall patch.base (8 * unit) ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let upper := openUpperHalfBall (0 : SpatialIndex) patch.base (8 * unit)
  let whole := ball patch.base (8 * unit)
  let metric := patch.regularityMetric
  let principal := transposedWeightedInverseMetric metric
  let coefficient : TensorField := fun coordinate => (metric coordinate)⁻¹
  let weight := patch.regularityWeight drift
  let reg := regularizer ∘ patch.coordinates.parametrization
  let force := patch.regularityForcing forcing lift
  let scalarLift := lift ∘ patch.coordinates.parametrization
  let corrected := patch.correctedScalar function lift
  let shift := gradientWithin scalarLift (closedUpperHalfSpace (0 : SpatialIndex))
  let source := RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace 0)
    coefficient weight reg force scalarLift corrected 1
  obtain ⟨_extension, operator, ⟨hoperator⟩, _hglobal, htransport, hzeroth,
      _hextension, hlocalOperator, _hcoefficients⟩ :=
    BoundaryPoint.exists_sheared_reflected_operator_and_boundary_coefficients patch.center data
      patch.change patch.formula patch.forward_smooth patch.inverse_smooth patch.coefficient_smooth
      patch.maps_halfSpace patch.base patch.base_normal (16 * unit) (by positivity)
      (fun _ hcoordinate => patch.closedBall_subset_source (closedBall_subset_closedBall
        ((show 16 * unit < patch.radius by linarith).le.trans patch.radius_le_outerRadius) hcoordinate.1))
  have hprincipal (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ whole) :
      operator.a coordinate = reflectedMatrix 0 principal coordinate :=
    hlocalOperator coordinate (ball_subset_ball (show 8 * unit ≤ 16 * unit by linarith) hcoordinate)
  have hrawRestricted : LocalWeakSol whole operator.a operator.b operator.c
      (evenExtension 0 source) (evenExtension 0 corrected)
      (gradientExtension 0 (fun index => withinPartial 0 index corrected)) :=
    patch.reflected_corrected_equation_of_raw_boundary_residual (8 * unit) (by positivity) houterPatch
      function drift regularizer forcing lift (hfunction.of_le (by norm_num))
      hdrift.continuous hregularizer.continuous hforcing.continuous hlift hliftNeumann operator
      hprincipal htransport hzeroth
      (fun test htest hsupport hsubset => (hraw test htest hsupport
        (hsubset.trans (ball_subset_ball (by linarith)))).2)
  obtain ⟨hmetric, hpositive⟩ := patch.regularityMetric_smooth_and_positive houterPatch.le
  have hscalar {order : ℕ∞ω} (horder : order ≤ (∞ : ℕ∞ω)) (value : M → ℝ)
      (hvalue : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) order value)
      (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ compact) :
      ContDiffWithinAt ℝ order (value ∘ patch.coordinates.parametrization)
        (closedUpperHalfSpace (0 : SpatialIndex)) coordinate :=
    patch.scalar_contDiffWithinAt_of_contMDiff horder value hvalue
      ⟨closedBall_subset_ball houterPatch hcoordinate.1, hcoordinate.2⟩
  have hinverse (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ compact) :
      ContDiffWithinAt ℝ ∞ coefficient (closedUpperHalfSpace (0 : SpatialIndex)) coordinate :=
    contDiffWithinAt_tensor_inverse (hmetric coordinate hcoordinate) (hpositive coordinate hcoordinate).det_pos.ne'
  have hdensity (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ compact) :
      ContDiffWithinAt ℝ ∞ (fun other => Real.sqrt (metric other).det)
        (closedUpperHalfSpace (0 : SpatialIndex)) coordinate :=
    (contDiffWithinAt_tensor_det (fun row column =>
      (tensorEntryMap row column).contDiff.contDiffAt.comp_contDiffWithinAt coordinate
        (hmetric coordinate hcoordinate))).sqrt (hpositive coordinate hcoordinate).det_pos.ne'
  have hprincipalSmooth (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ compact) :
      ContDiffWithinAt ℝ ∞ principal (closedUpperHalfSpace (0 : SpatialIndex)) coordinate := by
    apply contDiffWithinAt_pi.mpr
    intro row
    apply contDiffWithinAt_pi.mpr
    intro column
    exact (tensorEntryMap column row).contDiff.contDiffAt.comp_contDiffWithinAt coordinate
      (weightedInverseMetric_contDiffWithinAt (hmetric coordinate hcoordinate)
        (hpositive coordinate hcoordinate).det_pos)
  have hprincipalPositive (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ compact) :
      0 < principal coordinate 0 0 := by
    change 0 < Real.sqrt (metric coordinate).det * (metric coordinate)⁻¹ 0 0
    exact mul_pos (Real.sqrt_pos.mpr (hpositive coordinate hcoordinate).det_pos)
      (hpositive coordinate hcoordinate).inv.diag_pos
  have hmixed : ∀ row column, ¬(row = (0 : SpatialIndex) ↔ column = 0) →
      ∀ coordinate ∈ whole, coordinate 0 = 0 → principal coordinate row column = 0 :=
    patch.regularityPrincipal_mixed_zero houterPatch
  have hweight (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ compact) :
      ContDiffWithinAt ℝ ∞ weight (closedUpperHalfSpace (0 : SpatialIndex)) coordinate :=
    (hdensity coordinate hcoordinate).mul (hscalar le_rfl drift hdrift coordinate hcoordinate)
  have hreg (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ compact) :
      ContDiffWithinAt ℝ ∞ reg (closedUpperHalfSpace (0 : SpatialIndex)) coordinate :=
    hscalar le_rfl regularizer hregularizer coordinate hcoordinate
  have hlaplacian : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.laplacian lift) :=
    fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point))
  have hforce (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ compact) :
      ContDiffWithinAt ℝ ∞ force (closedUpperHalfSpace (0 : SpatialIndex)) coordinate :=
    (hdensity coordinate hcoordinate).mul ((hscalar le_rfl forcing hforcing coordinate hcoordinate).add
      (hscalar le_rfl (data.laplacian lift) hlaplacian coordinate hcoordinate))
  have hliftCoordinate (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ compact) :
      ContDiffWithinAt ℝ ∞ scalarLift (closedUpperHalfSpace (0 : SpatialIndex)) coordinate :=
    hscalar le_rfl lift hlift coordinate hcoordinate
  have hcorrected (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ compact) :
      ContDiffWithinAt ℝ 2 corrected (closedUpperHalfSpace (0 : SpatialIndex)) coordinate :=
    (hscalar (by simp) function hfunction coordinate hcoordinate).sub
      ((hliftCoordinate coordinate hcoordinate).of_le (by simp))
  have hshift (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ compact) :
      ContDiffWithinAt ℝ ∞ shift (closedUpperHalfSpace (0 : SpatialIndex)) coordinate := by
    change ContDiffWithinAt ℝ ∞
      (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm
        (fderivWithin ℝ scalarLift (closedUpperHalfSpace (0 : SpatialIndex)) other))
      (closedUpperHalfSpace (0 : SpatialIndex)) coordinate
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp_contDiffWithinAt
      coordinate ((hliftCoordinate coordinate hcoordinate).fderivWithin_right
        (uniqueDiffOn_closedUpperHalfSpace 0) (m := ∞) (by simp) hcoordinate.2)
  have hcompact : IsCompact compact := (isCompact_closedBall patch.base (8 * unit)).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hupperOpen : IsOpen upper := isOpen_openUpperHalfBall 0 patch.base (8 * unit)
  have hupperCompact : upper ⊆ compact := by
    intro coordinate hcoordinate
    refine ⟨ball_subset_closedBall hcoordinate.1, ?_⟩
    change 0 ≤ coordinate (0 : SpatialIndex)
    exact (show 0 < coordinate (0 : SpatialIndex) from hcoordinate.2).le
  have hvalueL2 : MemLp corrected 2 (volume.restrict upper) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hupperOpen.measurableSet hcompact hupperCompact
      (fun coordinate hcoordinate => (hcorrected coordinate hcoordinate).continuousWithinAt.mono inter_subset_right) 2
  have hgradientL2 (direction : SpatialIndex) : MemLp (withinPartial 0 direction corrected) 2
      (volume.restrict upper) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hupperOpen.measurableSet hcompact hupperCompact
      (fun coordinate hcoordinate =>
        ((((hcorrected coordinate hcoordinate).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).continuousWithinAt_fderivWithin
          (uniqueDiffOn_closedUpperHalfSpace 0) one_ne_zero hcoordinate.2).clm_apply
            continuousWithinAt_const).mono inter_subset_right) 2
  have hcoercive (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ compact) (vector : SpatialPoint) :
      0 ≤ ⟪Elliptic.matrixCLM (coefficient coordinate) vector, vector⟫ := by
    by_cases hzero : vector = 0
    · simp [hzero]
    · exact (coordinatePrincipal_positive (hpositive coordinate hcoordinate) vector hzero).le
  have hsourceContinuous : ContinuousOn source compact := by
    intro coordinate hcoordinate
    have hrawC2 : ContDiffWithinAt ℝ 2
        (fun other => corrected other + (1 : ℝ) * scalarLift other)
        (closedUpperHalfSpace (0 : SpatialIndex)) coordinate :=
      (hcorrected coordinate hcoordinate).add
        (contDiffWithinAt_const.mul ((hliftCoordinate coordinate hcoordinate).of_le (by simp)))
    have hsourceAt := RegularizedNorm.weightedCoordinateSourceWithin_contDiffWithinAt_order
      (order := (1 : ℕ∞ω)) (uniqueDiffOn_closedUpperHalfSpace 0) hcoordinate.2
      ((hinverse coordinate hcoordinate).of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
      ((hweight coordinate hcoordinate).of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
      ((hreg coordinate hcoordinate).of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
      ((hforce coordinate hcoordinate).of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
      hrawC2 (hcoercive coordinate hcoordinate) 1
      (by
        change 1 * regularizer (patch.coordinates.parametrization coordinate) ≠ 0
        simpa only [one_mul] using
          (hregularizerPositive (patch.coordinates.parametrization coordinate)).ne')
    exact hsourceAt.continuousWithinAt.mono inter_subset_right
  have hsourceL2 : MemLp source 2 (volume.restrict upper) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hupperOpen.measurableSet hcompact hupperCompact
      hsourceContinuous 2
  have hcorrectedOn : ContDiffOn ℝ 1 corrected upper := by
    intro coordinate hcoordinate
    exact (((hcorrected coordinate (hupperCompact hcoordinate)).of_le (by norm_num)).contDiffAt
      (closedUpperHalfSpace_mem_nhds 0 hcoordinate.2)).contDiffWithinAt
  have hweakGradient : HasWeakGradOn upper corrected (fun direction => withinPartial 0 direction corrected) := by
    apply (hasWeakGradOn_of_coordinate_contDiffOn hupperOpen hcorrectedOn).congr_ae EventuallyEq.rfl
    intro direction
    filter_upwards [ae_restrict_mem hupperOpen.measurableSet] with coordinate hcoordinate
    exact (withinPartial_eq_partialDerivative 0 direction corrected hcoordinate.2).symm
  obtain ⟨hfullGradient, _hupperValue, hfullValue, _hnorm, hfullDerivatives⟩ :=
    evenExtension_H1_on_innerBall_of_weakH1 0 patch.base patch.base_normal (8 * unit) (7 * unit)
      (by positivity) (by linarith) hvalueL2 hgradientL2 hweakGradient
  let full := ball patch.base (7 * unit)
  have hfullDerivative (direction : SpatialIndex) :
      MemLp (gradientExtension 0 (fun index => withinPartial 0 index corrected) direction) 2
        (volume.restrict full) := (hfullDerivatives direction).choose_spec.choose
  have hfullSubset : full ⊆ whole := ball_subset_ball (show 7 * unit ≤ 8 * unit by linarith)
  have hfullSource : MemLp (evenExtension 0 source) 2 (volume.restrict full) :=
    (memLp_signedExtension_on_ball 0 1 (8 * unit) patch.base patch.base_normal hsourceL2).mono_measure
      (Measure.restrict_mono_set volume hfullSubset)
  let value := hfullValue.toLp (evenExtension 0 corrected)
  let gradientClass := fun direction => (hfullDerivative direction).toLp
    (gradientExtension 0 (fun index => withinPartial 0 index corrected) direction)
  let sourceClass := hfullSource.toLp (evenExtension 0 source)
  have hderivative (direction : SpatialIndex) : HasWeakDerivOn full direction value (gradientClass direction) :=
    hasWeakDerivOn_of_hasWeakGradOn_toLp hfullValue hfullDerivative hfullGradient direction
  have hfullWeak : LocalWeakSol full operator.a operator.b operator.c sourceClass value
      (fun direction => gradientClass direction) :=
    localWeakSol_congr_representatives operator hfullValue.coeFn_toLp.symm hfullSource.coeFn_toLp.symm
      (fun direction => (hfullDerivative direction).coeFn_toLp.symm)
      (WeakComparison.localWeakSol_restrict (operator := operator) hfullSubset hrawRestricted)
  have heven := even_ae_of_eq_evenExtension 0 patch.base patch.base_normal (7 * unit) hfullValue.coeFn_toLp
  let actualSource := fun coordinate => weight coordinate * RegularizedNorm.metricValue
    (Elliptic.matrixCLM (coefficient coordinate))
    (WithLp.toLp 2 (fun index => gradientClass index coordinate) + shift coordinate)
    (reg coordinate) + force coordinate
  have hsourceOnUpper : source =ᵐ[volume.restrict (openUpperHalfBall 0 patch.base (7 * unit))] actualSource := by
    filter_upwards [Filter.eventually_all.mpr (fun direction =>
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hfullDerivative direction).coeFn_toLp),
      ae_restrict_mem (isOpen_openUpperHalfBall 0 patch.base (7 * unit)).measurableSet]
      with coordinate hgradient hcoordinate
    have hvector : gradientWithin corrected (closedUpperHalfSpace 0) coordinate =
        WithLp.toLp 2 (fun direction => gradientClass direction coordinate) := by
      ext direction
      rw [gradientWithin_coordinate_apply]
      have h := hgradient direction
      change gradientClass direction coordinate =
        gradientExtension 0 (fun index => withinPartial 0 index corrected) direction coordinate at h
      rw [gradientExtension, signedExtension_of_nonneg 0 (reflectionSign 0 direction) _ hcoordinate.2.le] at h
      exact h.symm
    have hgradientAdd : gradientWithin (fun other => corrected other + (1 : ℝ) * scalarLift other)
        (closedUpperHalfSpace 0) coordinate =
        gradientWithin corrected (closedUpperHalfSpace 0) coordinate + shift coordinate := by
      ext direction
      simp only [gradientWithin_coordinate_apply, PiLp.add_apply]
      have hcompactPoint : coordinate ∈ compact := by
        refine ⟨ball_subset_closedBall (ball_subset_ball (by linarith) hcoordinate.1), ?_⟩
        change 0 ≤ coordinate (0 : SpatialIndex)
        exact (show 0 < coordinate (0 : SpatialIndex) from hcoordinate.2).le
      simpa only [one_mul, shift, gradientWithin_coordinate_apply] using
        WeakRegularizedSource.withinPartial_affine_lift 0 direction corrected scalarLift 1 hcompactPoint.2
          ((hcorrected coordinate hcompactPoint).of_le (by norm_num))
          ((hliftCoordinate coordinate hcompactPoint).of_le (by simp))
    change weight coordinate * RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient coordinate))
      (gradientWithin (fun other => corrected other + 1 * scalarLift other) (closedUpperHalfSpace 0) coordinate)
      (1 * reg coordinate) + 1 * force coordinate = actualSource coordinate
    rw [hgradientAdd, hvector]
    simp only [one_mul, actualSource]
  have hsourceFormula : (sourceClass : SpatialPoint → ℝ) =ᵐ[volume.restrict full] evenExtension 0 actualSource :=
    hfullSource.coeFn_toLp.trans (evenExtension_congr_ae_on_upperHalfBall 0 patch.base patch.base_normal
      (7 * unit) hsourceOnUpper)
  have hmiddleSubset : closedBall patch.base (4 * unit) ∩ closedUpperHalfSpace (0 : SpatialIndex) ⊆ compact :=
    fun _ hcoordinate => ⟨closedBall_subset_closedBall (by linarith) hcoordinate.1, hcoordinate.2⟩
  have hdataSubset : closedBall patch.base (6 * unit) ∩ closedUpperHalfSpace (0 : SpatialIndex) ⊆ compact :=
    fun _ hcoordinate => ⟨closedBall_subset_closedBall (by linarith) hcoordinate.1, hcoordinate.2⟩
  obtain ⟨thirdCoefficients⟩ := BoundaryH3.exists_boundaryThirdDerivativeCoefficients operator hoperator
    principal patch.base patch.base_normal (3 * unit) (4 * unit) (7 * unit)
    (by positivity) (by linarith) (by linarith)
    (fun row column coordinate hcoordinate =>
      ((tensorEntryMap row column).contDiff.contDiffAt.comp_contDiffWithinAt coordinate
        (hprincipalSmooth coordinate (hmiddleSubset hcoordinate))).of_le (by simp))
    (fun row column hparity coordinate hcoordinate hzero =>
      hmixed row column hparity coordinate (ball_subset_ball (by linarith) hcoordinate) hzero)
    (fun coordinate hcoordinate => hprincipal coordinate (ball_subset_ball (by linarith) hcoordinate))
  obtain ⟨representative, hrepresentative, _hpartials, hsmooth⟩ :=
    BoundaryHigherRegularity.exists_smooth_representative_of_regularized_H1_solution
      operator hoperator htransport hzeroth patch.base patch.base_normal
      (radius := unit) (representativeRadius := 2 * unit) (h3Radius := 3 * unit)
      (middleRadius := 4 * unit) (sourceRadius := 5 * unit) (h2Radius := 6 * unit) (outerRadius := 7 * unit)
      hunit (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      thirdCoefficients principal coefficient weight reg force shift
      (fun coordinate hcoordinate => hprincipal coordinate (ball_subset_ball (by linarith) hcoordinate))
      (fun coordinate hcoordinate => hprincipalSmooth coordinate
        ⟨closedBall_subset_closedBall (by linarith) hcoordinate.1, hcoordinate.2⟩)
      (fun coordinate hcoordinate => hprincipalPositive coordinate
        ⟨closedBall_subset_closedBall (by linarith) hcoordinate.1, hcoordinate.2⟩)
      (fun row column hparity coordinate hcoordinate hzero =>
        hmixed row column hparity coordinate (ball_subset_ball (by linarith) hcoordinate) hzero)
      (fun coordinate hcoordinate => hinverse coordinate (hdataSubset hcoordinate))
      (fun coordinate hcoordinate => hweight coordinate (hdataSubset hcoordinate))
      (fun coordinate hcoordinate => hreg coordinate (hdataSubset hcoordinate))
      (fun coordinate hcoordinate => hforce coordinate (hdataSubset hcoordinate))
      (fun coordinate hcoordinate => hshift coordinate (hdataSubset hcoordinate))
      (fun coordinate hcoordinate => coordinatePrincipal_symmetric (hpositive coordinate (hdataSubset hcoordinate)))
      (fun coordinate hcoordinate vector hvector =>
        coordinatePrincipal_positive (hpositive coordinate (hdataSubset hcoordinate)) vector hvector)
      (fun coordinate _ => (hregularizerPositive (patch.coordinates.parametrization coordinate)).ne')
      value sourceClass gradientClass hderivative heven hsourceFormula hfullWeak
  let smallUpper := openUpperHalfBall (0 : SpatialIndex) patch.base unit
  let smallClosed := ball patch.base unit ∩ closedUpperHalfSpace (0 : SpatialIndex)
  have hsmallCompact : smallClosed ⊆ compact := fun _ hcoordinate =>
    ⟨ball_subset_closedBall (ball_subset_ball (by linarith) hcoordinate.1), hcoordinate.2⟩
  have hrepresentativeEq : representative =ᵐ[volume.restrict smallUpper] corrected := by
    apply hrepresentative.trans
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left.trans (ball_subset_ball (by linarith))) hfullValue.coeFn_toLp,
      ae_restrict_mem (isOpen_openUpperHalfBall 0 patch.base unit).measurableSet]
      with coordinate hvalue hcoordinate
    rw [hvalue]
    exact signedExtension_of_nonneg 0 1 corrected hcoordinate.2.le
  have hsmallOpen : IsOpen smallUpper := isOpen_openUpperHalfBall 0 patch.base unit
  have hsmallSubset : smallUpper ⊆ smallClosed := by
    intro coordinate hcoordinate
    refine ⟨hcoordinate.1, ?_⟩
    change 0 ≤ coordinate (0 : SpatialIndex)
    exact (show 0 < coordinate (0 : SpatialIndex) from hcoordinate.2).le
  have hrepContinuous : ContinuousOn representative smallClosed :=
    fun coordinate hcoordinate => (hsmooth coordinate hcoordinate).continuousWithinAt.mono inter_subset_right
  have hcorrectedContinuous : ContinuousOn corrected smallClosed :=
    fun coordinate hcoordinate => (hcorrected coordinate (hsmallCompact hcoordinate)).continuousWithinAt.mono inter_subset_right
  have hpointwise : EqOn representative corrected smallUpper :=
    Measure.eqOn_open_of_ae_eq hrepresentativeEq hsmallOpen
      (hrepContinuous.mono hsmallSubset) (hcorrectedContinuous.mono hsmallSubset)
  have hclosure : smallClosed ⊆ closure smallUpper := by
    intro coordinate hcoordinate
    have hhalf : coordinate ∈ closure (upperHalfSpace (0 : SpatialIndex)) := by
      simpa only [upperHalfSpace, closure_open_halfSpace, closedUpperHalfSpace, mem_setOf_eq] using hcoordinate.2
    exact isOpen_ball.inter_closure ⟨hcoordinate.1, hhalf⟩
  have hequal : EqOn representative corrected smallClosed :=
    hpointwise.of_subset_closure hrepContinuous hcorrectedContinuous hsmallSubset hclosure
  have hcorrectedSmooth (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ smallClosed) :
      ContDiffWithinAt ℝ ∞ corrected (closedUpperHalfSpace (0 : SpatialIndex)) coordinate := by
    apply (hsmooth coordinate hcoordinate).congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hcoordinate.1), self_mem_nhdsWithin]
        with other hball hhalf
      exact (hequal ⟨hball, hhalf⟩).symm
    · exact (hequal hcoordinate).symm
  have hrawSmooth : ContDiffOn ℝ ∞ (function ∘ patch.coordinates.parametrization) smallClosed := by
    intro coordinate hcoordinate
    have hadd := (hcorrectedSmooth coordinate hcoordinate).add
      (hliftCoordinate coordinate (hsmallCompact hcoordinate))
    have hraw : (fun other => corrected other + scalarLift other) =
        function ∘ patch.coordinates.parametrization := by
      funext other
      simp only [corrected, scalarLift, BoundaryScalarPatch.correctedScalar, Function.comp_apply, sub_add_cancel]
    rw [hraw] at hadd
    exact hadd.mono inter_subset_right
  let neighborhood := patch.coordinates.domain ∩ patch.coordinates.coordinate ⁻¹' ball patch.base unit
  have hopen : IsOpen neighborhood :=
    patch.coordinates.coordinate_smooth.continuousOn.isOpen_inter_preimage patch.coordinates.domain_open isOpen_ball
  have hcoordinateCenter : patch.coordinates.coordinate patch.center.val = patch.base := by
    change patch.change.symm patch.base = patch.base
    exact patch.inverse_base
  have hcenterMember : patch.center.val ∈ neighborhood := by
    refine ⟨patch.coordinates.center_mem_domain, ?_⟩
    change patch.coordinates.coordinate patch.center.val ∈ ball patch.base unit
    rw [hcoordinateCenter]
    exact mem_ball_self hunit
  have hmaps : MapsTo patch.coordinates.coordinate neighborhood smallClosed := by
    intro point hpoint
    refine ⟨hpoint.2, ?_⟩
    have hmodel := (patch.coordinates.coordinate_mapsTo hpoint.1).2
    simpa only [range_modelWithCornersEuclideanHalfSpace, closedUpperHalfSpace] using hmodel
  have hcomposition : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      ((function ∘ patch.coordinates.parametrization) ∘ patch.coordinates.coordinate) neighborhood :=
    hrawSmooth.contMDiffOn.comp (patch.coordinates.coordinate_smooth.mono inter_subset_left) hmaps
  have hlocal : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function neighborhood := by
    apply hcomposition.congr
    intro point hpoint
    change function point = function (patch.coordinates.parametrization (patch.coordinates.coordinate point))
    rw [patch.coordinates.parametrization_coordinate point hpoint.1]
  have hresult := hlocal.contMDiffAt (hopen.mem_nhds hcenterMember)
  simpa only [hcenter] using hresult

theorem LocalScalarWeakEquations.smooth_of_C2
    (data : SmoothInitialData M) (function drift regularizer forcing lift : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1)
    (hweak : LocalScalarWeakEquations data function drift regularizer forcing) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function := by
  intro point
  by_cases hinterior : (𝓡∂ 3).IsInteriorPoint point
  · exact interior_smooth_of_C2_local_equation data function drift regularizer forcing
      hfunction hdrift hregularizer hforcing hregularizerPositive hweak point hinterior
  · let boundaryPoint : BoundaryPoint M :=
      ⟨point, (𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint point |>.mpr hinterior⟩
    exact boundary_smooth_of_C2_local_equation data function drift regularizer forcing lift
      hfunction hdrift hregularizer hforcing hlift hregularizerPositive hliftNeumann hweak boundaryPoint

end

end JSPPenrose
