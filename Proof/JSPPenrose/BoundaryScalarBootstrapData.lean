module

public import JSPPenrose.CorrectedBoundaryReflection
public import JSPPenrose.BoundaryC1WeakH3
public import JSPPenrose.ShiftedSecondTangentialEquation

/-!
The C1 raw scalar and its actual boundary residual supply the local
boundary bootstrap data. The reflected operator comes from the sheared
metric. Its first H2 estimate, the weak H1 regularity of the shifted
source, and the differentiated equations supply all derivative fields.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open NeumannReflection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace BoundaryScalarPatch

theorem regularityPrincipal_mixed_zero
    {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    {radius : ℝ} (hradius : radius < patch.radius) :
    ∀ row column, ¬(row = 0 ↔ column = 0) →
      ∀ point ∈ ball patch.base radius, point (0 : SpatialIndex) = 0 →
        transposedWeightedInverseMetric patch.regularityMetric point row column = 0 := by
  intro row column hparity point hpoint hzero
  have hsource : point ∈ patch.change.source :=
    patch.closedBall_subset_source (closedBall_subset_closedBall
      (hradius.le.trans patch.radius_le_outerRadius) (ball_subset_closedBall hpoint))
  have htarget : point ∈ (extChartAt (𝓡∂ 3) patch.center.val).target := by
    have h := patch.maps_halfSpace ⟨hsource, by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hzero.ge⟩
    rw [patch.formula] at h
    change BoundaryShear.shearMap 0 patch.coefficient point ∈
      (extChartAt (𝓡∂ 3) patch.center.val).target at h
    rw [BoundaryShear.shearMap_fix_interface 0 patch.coefficient point hzero] at h
    exact h
  have hmixed := BoundaryShear.actual_pulledBackMetric_inverse_mixed_zero 0
    (BoundaryPoint.metricInBoundaryCoordinates patch.center data) hzero
    (BoundaryPoint.metricInBoundaryCoordinates_posDef patch.center data htarget)
  change Real.sqrt (patch.regularityMetric point).det *
    (patch.regularityMetric point)⁻¹ column row = 0
  by_cases hrow : row = 0
  · have hcolumn : column ≠ 0 := fun hcolumn => hparity (iff_of_true hrow hcolumn)
    subst row
    have hentry : (patch.regularityMetric point)⁻¹ column 0 = 0 := by
      simpa only [regularityMetric, BoundaryScalarPatch.coefficient] using hmixed.1 column hcolumn
    rw [hentry, mul_zero]
  · have hcolumn : column = 0 := by
      by_contra hcolumn
      exact hparity (iff_of_false hrow hcolumn)
    subst column
    have hentry : (patch.regularityMetric point)⁻¹ 0 row = 0 := by
      simpa only [regularityMetric, BoundaryScalarPatch.coefficient] using hmixed.2 row hrow
    rw [hentry, mul_zero]

theorem exists_bootstrap_of_raw_boundary_residual
    {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    (residualRadius : ℝ) (hresidualRadius : 0 < residualRadius)
    (function coefficient regularizer forcing lift : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function)
    (hcoefficient : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1)
    (hraw : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
      tsupport test ⊆ ball patch.base residualRadius →
      let source := fun point => Real.sqrt (patch.regularityMetric point).det *
        data.regularizedLaplacianSource function coefficient regularizer forcing
          (patch.coordinates.parametrization point)
      IntegrableOn (coordinateWeakResidual (transposedWeightedInverseMetric patch.regularityMetric)
        (fun direction => partialD direction (function ∘ patch.coordinates.parametrization)) source test)
        (upperHalfSpace (0 : SpatialIndex)) volume ∧
      (∫ point in upperHalfSpace (0 : SpatialIndex),
        coordinateWeakResidual (transposedWeightedInverseMetric patch.regularityMetric)
          (fun direction => partialD direction (function ∘ patch.coordinates.parametrization)) source test point) =
        ∫ coordinate : Fin 2 → ℝ,
          test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
            BoundaryPoint.coordinateBoundaryDensity patch.center data
              (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)) :
    Nonempty (BoundaryScalarBootstrapInput data function coefficient regularizer forcing lift patch.center) := by
  let unit := min residualRadius patch.radius / 16
  have hunit : 0 < unit := div_pos (lt_min hresidualRadius patch.radius_pos) (by norm_num)
  have hunitResidual : 16 * unit ≤ residualRadius := by
    dsimp only [unit]
    linarith [min_le_left residualRadius patch.radius]
  have hunitPatch : 16 * unit ≤ patch.radius := by
    dsimp only [unit]
    linarith [min_le_right residualRadius patch.radius]
  have hgeometryPatch : 14 * unit < patch.radius := by linarith
  have hregularPatch : 12 * unit < patch.radius := by linarith
  have hregularResidual : 12 * unit < residualRadius := by linarith
  obtain ⟨_extension, operator, ⟨hoperator⟩, _hglobalOperator, htransport, hzeroth,
      _hextension, hoperatorLocal, hthirdCoefficients⟩ :=
    BoundaryPoint.exists_sheared_reflected_operator_and_boundary_coefficients patch.center data
      patch.change patch.formula patch.forward_smooth patch.inverse_smooth patch.coefficient_smooth
      patch.maps_halfSpace patch.base patch.base_normal (14 * unit) (by positivity)
      (fun _ hpoint => patch.closedBall_subset_source (closedBall_subset_closedBall
        (hgeometryPatch.le.trans patch.radius_le_outerRadius) hpoint.1))
  obtain ⟨thirdCoefficients⟩ := hthirdCoefficients (8 * unit) (9 * unit)
    (by positivity) (by linarith) (by linarith)
  have hoperatorAt {radius : ℝ} (hradius : radius ≤ 14 * unit) :
      ∀ point ∈ ball patch.base radius,
        operator.a point = reflectedMatrix 0 (transposedWeightedInverseMetric patch.regularityMetric) point :=
    fun _ hpoint => hoperatorLocal _ (ball_subset_ball hradius hpoint)
  have hreflected := patch.reflected_corrected_equation_of_raw_boundary_residual
    (12 * unit) (by positivity) hregularPatch function coefficient regularizer forcing lift hfunction
    hcoefficient.continuous hregularizer.continuous hforcing.continuous hlift hliftNeumann operator
    (hoperatorAt (by linarith)) htransport hzeroth
    (fun test htest hsupport hsubset => hraw test htest hsupport
      (hsubset.trans (ball_subset_ball hregularResidual.le)))
  let compact := closedBall patch.base (12 * unit) ∩ closedUpperHalfSpace (0 : SpatialIndex)
  obtain ⟨hmetric, hpositive⟩ := patch.regularityMetric_smooth_and_positive hregularPatch.le
  have hscalar {order : ℕ∞ω} (horder : order ≤ ∞) (value : M → ℝ)
      (hvalue : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) order value)
      (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ order (value ∘ patch.coordinates.parametrization)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    patch.scalar_contDiffWithinAt_of_contMDiff horder value hvalue
      ⟨closedBall_subset_ball hregularPatch hpoint.1, hpoint.2⟩
  have hinverse (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 2 (fun other => (patch.regularityMetric other)⁻¹)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    (contDiffWithinAt_tensor_inverse (hmetric point hpoint) (hpositive point hpoint).det_pos.ne').of_le
      (by simp)
  have hdensity (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ (fun other => Real.sqrt (patch.regularityMetric other).det)
        (closedUpperHalfSpace (0 : SpatialIndex)) point := by
    have hdet := contDiffWithinAt_tensor_det (fun first second =>
      (tensorEntryMap first second).contDiff.contDiffAt.comp_contDiffWithinAt point (hmetric point hpoint))
    exact hdet.sqrt (hpositive point hpoint).det_pos.ne'
  have hlaplacian : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.laplacian lift) :=
    fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point))
  have hweight (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 2 (patch.regularityWeight coefficient)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    ((hdensity point hpoint).mul (hscalar le_rfl coefficient hcoefficient point hpoint)).of_le (by simp)
  have hregularizerCoordinate (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 2 (regularizer ∘ patch.coordinates.parametrization)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    (hscalar le_rfl regularizer hregularizer point hpoint).of_le (by simp)
  have hforcingCoordinate (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 2 (patch.regularityForcing forcing lift)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    ((hdensity point hpoint).mul ((hscalar le_rfl forcing hforcing point hpoint).add
      (hscalar le_rfl (data.laplacian lift) hlaplacian point hpoint))).of_le (by simp)
  have hliftCoordinate (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 3 (lift ∘ patch.coordinates.parametrization)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    (hscalar le_rfl lift hlift point hpoint).of_le (by simp)
  have hcorrected (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 1 (patch.correctedScalar function lift)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    (hscalar (by simp) function hfunction point hpoint).sub
      ((hscalar le_rfl lift hlift point hpoint).of_le (by simp))
  have hcoercive (point : SpatialPoint) (hpoint : point ∈ compact) (value : SpatialPoint) :
      0 ≤ ⟪Elliptic.matrixCLM ((patch.regularityMetric point)⁻¹) value, value⟫ := by
    by_cases hzero : value = 0
    · simp [hzero]
    · exact (coordinatePrincipal_positive (hpositive point hpoint) value hzero).le
  have hnonzero (point : SpatialPoint) (_hpoint : point ∈ compact) :
      (regularizer ∘ patch.coordinates.parametrization) point ≠ 0 :=
    (hregularizerPositive (patch.coordinates.parametrization point)).ne'
  obtain ⟨hessian, third, hhessian, hthird⟩ :=
    BoundaryH3.exists_C1_shifted_reflected_third_weak_derivatives
      operator hoperator htransport hzeroth patch.base patch.base_normal
      (radius := 8 * unit) (middleRadius := 9 * unit) (sourceRadius := 10 * unit)
      (h2Radius := 11 * unit) (outerRadius := 12 * unit)
      (by positivity) (by linarith) (by linarith) (by linarith) (by linarith) thirdCoefficients
      (fun point => (patch.regularityMetric point)⁻¹) (patch.regularityWeight coefficient)
      (regularizer ∘ patch.coordinates.parametrization) (patch.regularityForcing forcing lift)
      (lift ∘ patch.coordinates.parametrization) (patch.correctedScalar function lift)
      (fun point hp => (hinverse point hp).of_le (by norm_num))
      (fun point hp => (hweight point hp).of_le (by norm_num))
      (fun point hp => (hregularizerCoordinate point hp).of_le (by norm_num))
      (fun point hp => (hforcingCoordinate point hp).of_le (by norm_num))
      (fun point hp => (hliftCoordinate point hp).of_le (by norm_num))
      hcorrected hcoercive hnonzero 1 one_ne_zero hreflected
  let hessianFunction (first direction : SpatialIndex) : SpatialPoint → ℝ := hessian direction first
  let thirdFunction (first direction last : SpatialIndex) : SpatialPoint → ℝ := third direction first last
  have hhessianFunction (first : SpatialIndex) :
      HasWeakGradOn (openUpperHalfBall 0 patch.base (8 * unit))
        (withinPartial 0 first (patch.correctedScalar function lift)) (hessianFunction first) := hhessian first
  have hthirdFunction (first direction : SpatialIndex) :
      HasWeakGradOn (openUpperHalfBall 0 patch.base (8 * unit))
        (hessianFunction first direction) (thirdFunction first direction) := hthird direction first
  have hhessianL2 (first direction : SpatialIndex) : MemLp (hessianFunction first direction) 2
      (volume.restrict (openUpperHalfBall 0 patch.base (8 * unit))) := MeasureTheory.Lp.memLp (hessian direction first)
  have hthirdL2 (first direction last : SpatialIndex) : MemLp (thirdFunction first direction last) 2
      (volume.restrict (openUpperHalfBall 0 patch.base (8 * unit))) := MeasureTheory.Lp.memLp (third direction first last)
  have hsmaller {radius : ℝ} (hradius : radius ≤ 12 * unit) :
      closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex) ⊆ compact :=
    inter_subset_inter_left _ (closedBall_subset_closedBall hradius)
  have hprincipal (row column : SpatialIndex) (point : SpatialPoint)
      (hpoint : point ∈ closedBall patch.base (4 * unit) ∩ closedUpperHalfSpace (0 : SpatialIndex)) :
      ContDiffWithinAt ℝ 3
        (fun other => transposedWeightedInverseMetric patch.regularityMetric other row column)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    ((tensorEntryMap column row).contDiff.contDiffAt.comp_contDiffWithinAt point
      (weightedInverseMetric_contDiffWithinAt (hmetric point (hsmaller (by linarith) hpoint))
        (hpositive point (hsmaller (by linarith) hpoint)).det_pos)).of_le (by simp)
  have hsourceBall := WeakComparison.localWeakSol_restrict (operator := operator)
    (ball_subset_ball (show 5 * unit ≤ 12 * unit by linarith)) hreflected
  have hsecond := BoundaryH4.exists_second_equations_of_C1_shifted_semilinear_and_H3
    operator hoperator htransport hzeroth 0 patch.base patch.base_normal
    (radius := 2 * unit) (middleRadius := 3 * unit) (h2Radius := 4 * unit)
    (sourceRadius := 5 * unit) (outerRadius := 8 * unit)
    (by positivity) (by linarith) (by linarith) (by linarith) (by linarith)
    (transposedWeightedInverseMetric patch.regularityMetric) (fun point => (patch.regularityMetric point)⁻¹)
    (patch.regularityWeight coefficient) (regularizer ∘ patch.coordinates.parametrization)
    (patch.regularityForcing forcing lift) (lift ∘ patch.coordinates.parametrization)
    (patch.correctedScalar function lift) hprincipal
    (patch.regularityPrincipal_mixed_zero (by linarith)) (hoperatorAt (by linarith))
    (fun point hp => hinverse point (hsmaller (by linarith) hp))
    (fun point hp => hweight point (hsmaller (by linarith) hp))
    (fun point hp => hregularizerCoordinate point (hsmaller (by linarith) hp))
    (fun point hp => hforcingCoordinate point (hsmaller (by linarith) hp))
    (fun point hp => hliftCoordinate point (hsmaller (by linarith) hp))
    (fun point hp => hcorrected point (hsmaller (by linarith) hp))
    hessianFunction thirdFunction hhessianFunction hthirdFunction hhessianL2 hthirdL2
    (fun point hp => hcoercive point (hsmaller (by linarith) hp))
    (fun point hp => hnonzero point (hsmaller (by linarith) hp)) 1 one_ne_zero hsourceBall
  have hupperBall : openUpperHalfBall 0 patch.base (3 * unit) ⊆ ball patch.base (12 * unit) :=
    inter_subset_left.trans (ball_subset_ball (by linarith))
  have hrestricted := WeakComparison.localWeakSol_restrict (operator := operator) hupperBall hreflected
  have hopen : IsOpen (openUpperHalfBall 0 patch.base (3 * unit)) :=
    isOpen_openUpperHalfBall 0 patch.base (3 * unit)
  have hvalue : evenExtension 0 (patch.correctedScalar function lift)
      =ᵐ[volume.restrict (openUpperHalfBall 0 patch.base (3 * unit))]
        patch.correctedScalar function lift := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with point hpoint
    exact signedExtension_of_nonneg 0 1 _ (show 0 < point 0 from hpoint.2).le
  have hsourceValue : evenExtension 0
      (RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace 0)
        (fun point => (patch.regularityMetric point)⁻¹) (patch.regularityWeight coefficient)
        (regularizer ∘ patch.coordinates.parametrization) (patch.regularityForcing forcing lift)
        (lift ∘ patch.coordinates.parametrization) (patch.correctedScalar function lift) 1)
      =ᵐ[volume.restrict (openUpperHalfBall 0 patch.base (3 * unit))]
        RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace 0)
          (fun point => (patch.regularityMetric point)⁻¹) (patch.regularityWeight coefficient)
          (regularizer ∘ patch.coordinates.parametrization) (patch.regularityForcing forcing lift)
          (lift ∘ patch.coordinates.parametrization) (patch.correctedScalar function lift) 1 := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with point hpoint
    exact signedExtension_of_nonneg 0 1 _ (show 0 < point 0 from hpoint.2).le
  have hgradientValue (index : SpatialIndex) :
      gradientExtension 0 (fun direction => withinPartial 0 direction (patch.correctedScalar function lift)) index
      =ᵐ[volume.restrict (openUpperHalfBall 0 patch.base (3 * unit))]
        withinPartial 0 index (patch.correctedScalar function lift) := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with point hpoint
    exact signedExtension_of_nonneg 0 (reflectionSign 0 index) _ (show 0 < point 0 from hpoint.2).le
  have hupperSolution := localWeakSol_congr_representatives
    operator hvalue hsourceValue hgradientValue hrestricted
  exact ⟨{
    patch := patch
    center_eq := rfl
    innerRadius := unit
    radius := 2 * unit
    middleRadius := 3 * unit
    outerRadius := 8 * unit
    inner_pos := hunit
    inner_lt := by linarith
    radius_lt := by linarith
    middle_lt := by linarith
    outer_lt := by linarith
    operator := operator
    operator_lipschitz := hoperator
    transport_zero := htransport
    zeroth_zero := hzeroth
    operator_eq := hoperatorAt (by linarith)
    hessian := hessianFunction
    third := thirdFunction
    hessian_weak := hhessianFunction
    third_weak := hthirdFunction
    hessian_L2 := hhessianL2
    third_L2 := hthirdL2
    corrected_equation := hupperSolution
    second_equation := hsecond
  }⟩

end BoundaryScalarPatch

theorem LocalScalarWeakEquations.exists_boundary_bootstrap
    (data : SmoothInitialData M) (function coefficient regularizer forcing lift : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function)
    (hcoefficient : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1)
    (hweak : LocalScalarWeakEquations data function coefficient regularizer forcing)
    (center : BoundaryPoint M) :
    Nonempty (BoundaryScalarBootstrapInput data function coefficient regularizer forcing lift center) := by
  obtain ⟨patch, hcenter, radius, hradius, _htarget, hraw⟩ := hweak.boundary_equation center
  have hraw' : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
      tsupport test ⊆ ball patch.base radius →
      let source := fun point => Real.sqrt (patch.regularityMetric point).det *
        data.regularizedLaplacianSource function coefficient regularizer forcing
          (patch.coordinates.parametrization point)
      IntegrableOn (coordinateWeakResidual (transposedWeightedInverseMetric patch.regularityMetric)
        (fun direction => partialD direction (function ∘ patch.coordinates.parametrization)) source test)
        (upperHalfSpace (0 : SpatialIndex)) volume ∧
      (∫ point in upperHalfSpace (0 : SpatialIndex),
        coordinateWeakResidual (transposedWeightedInverseMetric patch.regularityMetric)
          (fun direction => partialD direction (function ∘ patch.coordinates.parametrization)) source test point) =
        ∫ coordinate : Fin 2 → ℝ,
          test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
            BoundaryPoint.coordinateBoundaryDensity patch.center data
              (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) := by
    intro test htest hsupport hsubset
    exact (hraw test htest hsupport hsubset).2
  have hbootstrap := patch.exists_bootstrap_of_raw_boundary_residual radius hradius
    function coefficient regularizer forcing lift hfunction hcoefficient hregularizer hforcing hlift
    hregularizerPositive hliftNeumann hraw'
  simpa only [hcenter] using hbootstrap

theorem LocalScalarWeakEquations.classical_of_C1
    (data : SmoothInitialData M) (function coefficient regularizer forcing lift : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function)
    (hcoefficient : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1)
    (hweak : LocalScalarWeakEquations data function coefficient regularizer forcing) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function ∧
      ∀ point, (𝓡∂ 3).IsInteriorPoint point →
        -data.laplacian function point =
          data.regularizedLaplacianSource function coefficient regularizer forcing point :=
  LocalScalarWeakEquations.classical_of_boundary_bootstrap
    data function coefficient regularizer forcing lift hfunction hcoefficient hregularizer hforcing hlift
    hregularizerPositive hweak
    (LocalScalarWeakEquations.exists_boundary_bootstrap data function coefficient regularizer forcing lift
      hfunction hcoefficient hregularizer hforcing hlift hregularizerPositive hliftNeumann hweak)


theorem exists_C2_limit_of_cofinal_classical_scalar_solutions
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (coefficient regularizer forcing lift : M → ℝ)
    (hcoefficient : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1)
    (domain : ℕ → Set M) (sequence : ℕ → M → ℝ)
    (hcofinal : ∀ compact : Set M, IsCompact compact →
      ∀ᶠ index in atTop, compact ⊆ interior (domain index))
    (hregular : ∀ index, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) (domain index))
    (hequation : ∀ index point, point ∈ interior (domain index) →
      (𝓡∂ 3).IsInteriorPoint point →
      -data.laplacian (sequence index) point =
        data.regularizedLaplacianSource (sequence index) coefficient regularizer forcing point)
    (hneumann : ∀ index (point : BoundaryPoint M), point.val ∈ interior (domain index) →
      mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = -1)
    (tailBound : M → ℝ) (htailContinuous : Continuous tailBound)
    (htail : ∀ index point, point ∈ domain index → |sequence index point| ≤ tailBound point)
    (htailDecay : Tendsto tailBound (cocompact M) (𝓝 0)) :
    ∃ centers : Set M, centers.Countable ∧ ∃ region : centers → Set SpatialPoint,
      (∀ patch, IsCompact (region patch)) ∧
      (∀ patch, Convex ℝ (region patch)) ∧
      (∀ patch, UniqueDiffOn ℝ (region patch)) ∧
      (∀ patch, region patch ⊆ (extChartAt (𝓡∂ 3) patch.val).target) ∧
      (∀ point, ∃ patch : centers,
        point ∈ (extChartAt (𝓡∂ 3) patch.val).source ∧
        region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) patch.val point)) ∧
      ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : M → ℝ,
        ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 limit ∧
        TendstoLocallyUniformly
          (fun index => zeroExtendedNormalize (domain (subsequence index)) (sequence (subsequence index)) 1)
          limit atTop ∧
        (∀ point, Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence (subsequence index)) point)
          atTop (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point))) ∧
        (∀ patch,
          TendstoUniformlyOn
            (fun index => sequence (subsequence index) ∘ (extChartAt (𝓡∂ 3) patch.val).symm)
            (limit ∘ (extChartAt (𝓡∂ 3) patch.val).symm) atTop (region patch) ∧
          TendstoUniformlyOn
            (fun index => fderivWithin ℝ
              (sequence (subsequence index) ∘ (extChartAt (𝓡∂ 3) patch.val).symm) (region patch))
            (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) patch.val).symm) (region patch))
            atTop (region patch)) ∧
        (∀ point : BoundaryPoint M,
          mvfderiv (I := 𝓡∂ 3) limit point.val (data.boundaryUnitNormal.value point) = -1) ∧
        Tendsto limit (cocompact M) (𝓝 0) ∧
        (∀ point, |limit point| ≤ tailBound point) ∧
        LocalScalarWeakEquations data limit coefficient regularizer forcing ∧
        (∀ point, (𝓡∂ 3).IsInteriorPoint point →
          -data.laplacian limit point = data.regularizedLaplacianSource limit coefficient regularizer forcing point) := by
  exact exists_C2_limit_of_cofinal_classical_scalar_solutions_with_boundary_bootstrap
    endChart data coefficient regularizer forcing lift hcoefficient hregularizer hforcing hlift
    hregularizerPositive hliftNeumann domain sequence hcofinal hregular hequation hneumann
    tailBound htailContinuous htail htailDecay
    (fun candidate hcandidate hweak _hneumann =>
      LocalScalarWeakEquations.exists_boundary_bootstrap data candidate coefficient regularizer forcing lift
        hcandidate hcoefficient hregularizer hforcing hlift hregularizerPositive hliftNeumann hweak)

end

end JSPPenrose
