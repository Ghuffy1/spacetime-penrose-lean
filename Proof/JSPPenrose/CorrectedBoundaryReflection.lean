module

public import JSPPenrose.RawBoundaryCorrection

/-!
The actual raw boundary residual gives a reflected weak equation for the
homogeneous correction by the fixed Neumann lift. Only the original C1
scalar and smooth fixed data are used in this reflection step.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryScalarPatch

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem reflected_corrected_equation_of_raw_boundary_residual
    {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    (radius : ℝ) (hradius : 0 < radius) (hradiusPatch : radius < patch.radius)
    (function coefficient regularizer forcing lift : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function)
    (hcoefficient : Continuous coefficient) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1)
    (operator : FullEllipticOp 3)
    (hoperator : ∀ point ∈ ball patch.base radius,
      operator.a point = reflectedMatrix 0 (transposedWeightedInverseMetric patch.regularityMetric) point)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (hraw : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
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
              (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)) :
    LocalWeakSol (ball patch.base radius) operator.a operator.b operator.c
      (evenExtension 0 (RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace 0)
        (fun point => (patch.regularityMetric point)⁻¹) (patch.regularityWeight coefficient)
        (regularizer ∘ patch.coordinates.parametrization) (patch.regularityForcing forcing lift)
        (lift ∘ patch.coordinates.parametrization) (patch.correctedScalar function lift) 1))
      (evenExtension 0 (patch.correctedScalar function lift))
      (gradientExtension 0 (fun index => withinPartial 0 index (patch.correctedScalar function lift))) := by
  let compact := closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let region := openUpperHalfBall 0 patch.base radius
  let corrected := patch.correctedScalar function lift
  let source := RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace 0)
    (fun point => (patch.regularityMetric point)⁻¹) (patch.regularityWeight coefficient)
    (regularizer ∘ patch.coordinates.parametrization) (patch.regularityForcing forcing lift)
    (lift ∘ patch.coordinates.parametrization) corrected 1
  let principal := transposedWeightedInverseMetric patch.regularityMetric
  have hopen : IsOpen region := isOpen_openUpperHalfBall 0 patch.base radius
  have hcompact : IsCompact compact := (isCompact_closedBall patch.base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hsubset : region ⊆ compact := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point (0 : SpatialIndex)
    exact (show 0 < point (0 : SpatialIndex) from hpoint.2).le
  have hball (point : SpatialPoint) (hpoint : point ∈ compact) :
      point ∈ ball patch.base patch.radius ∩ closedUpperHalfSpace (0 : SpatialIndex) :=
    ⟨closedBall_subset_ball hradiusPatch hpoint.1, hpoint.2⟩
  have hrawC1 (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 1 (function ∘ patch.coordinates.parametrization)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    patch.scalar_contDiffWithinAt_of_contMDiff (by simp) function hfunction (hball point hpoint)
  have hliftC1 (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 1 (lift ∘ patch.coordinates.parametrization)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    patch.scalar_contDiffWithinAt_of_contMDiff (by simp) lift (hlift.of_le (by simp)) (hball point hpoint)
  have hcorrectedC1 (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 1 corrected (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    (hrawC1 point hpoint).sub (hliftC1 point hpoint)
  have hgradientContinuous : ContinuousOn
      (gradientWithin (function ∘ patch.coordinates.parametrization) (closedUpperHalfSpace (0 : SpatialIndex)))
      compact := by
    change ContinuousOn (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderivWithin ℝ (function ∘ patch.coordinates.parametrization) (closedUpperHalfSpace (0 : SpatialIndex)) point)) compact
    apply (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
    intro point hpoint
    exact ((hrawC1 point hpoint).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace 0) one_ne_zero hpoint.2).mono inter_subset_right
  obtain ⟨hmetric, hpositive⟩ := patch.regularityMetric_smooth_and_positive hradiusPatch.le
  have hinverse : ContinuousOn (fun point => (patch.regularityMetric point)⁻¹) compact :=
    fun point hpoint => ((contDiffWithinAt_tensor_inverse (hmetric point hpoint)
      (hpositive point hpoint).det_pos.ne').continuousWithinAt).mono inter_subset_right
  have hdensity : ContinuousOn (fun point => Real.sqrt (patch.regularityMetric point).det) compact := by
    intro point hpoint
    exact (((contDiffWithinAt_tensor_det (fun first second =>
      (tensorEntryMap first second).contDiff.contDiffAt.comp_contDiffWithinAt point (hmetric point hpoint))).sqrt
        (hpositive point hpoint).det_pos.ne').continuousWithinAt).mono inter_subset_right
  have hparametrization : ContinuousOn patch.coordinates.parametrization compact :=
    patch.coordinates.parametrization_smooth.continuousOn.mono (fun _ hpoint =>
      ⟨closedBall_subset_closedBall hradiusPatch.le hpoint.1, by
        simpa only [range_modelWithCornersEuclideanHalfSpace, closedUpperHalfSpace] using hpoint.2⟩)
  have hquadratic : ContinuousOn (fun point =>
      ⟪Elliptic.matrixCLM ((patch.regularityMetric point)⁻¹)
        (gradientWithin (function ∘ patch.coordinates.parametrization) (closedUpperHalfSpace 0) point),
        gradientWithin (function ∘ patch.coordinates.parametrization) (closedUpperHalfSpace 0) point⟫) compact :=
    ((RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn hinverse).clm_apply hgradientContinuous).inner
      hgradientContinuous
  have hlaplacian : Continuous (data.laplacian lift) :=
    (show ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.laplacian lift) from
      fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point))).continuous
  have hsourceContinuous : ContinuousOn source compact := by
    have hshifted : (fun point => corrected point + (1 : ℝ) * (lift ∘ patch.coordinates.parametrization) point) =
        function ∘ patch.coordinates.parametrization := by
      funext point
      simp only [corrected, BoundaryScalarPatch.correctedScalar, Function.comp_apply, one_mul, sub_add_cancel]
    dsimp only [source, RegularizedNorm.shiftedWeightedCoordinateSourceWithin]
    rw [hshifted]
    change ContinuousOn (fun point =>
      (Real.sqrt (patch.regularityMetric point).det *
          coefficient (patch.coordinates.parametrization point)) *
        Real.sqrt (inner ℝ
          (Elliptic.matrixCLM ((patch.regularityMetric point)⁻¹)
            (gradientWithin (function ∘ patch.coordinates.parametrization)
              (closedUpperHalfSpace 0) point))
          (gradientWithin (function ∘ patch.coordinates.parametrization)
            (closedUpperHalfSpace 0) point) +
          ((1 : ℝ) * regularizer (patch.coordinates.parametrization point)) ^ 2) +
        (1 : ℝ) * (Real.sqrt (patch.regularityMetric point).det *
          (forcing (patch.coordinates.parametrization point) +
            data.laplacian lift (patch.coordinates.parametrization point)))) compact
    simp only [one_mul]
    exact ((hdensity.mul (hcoefficient.comp_continuousOn hparametrization)).mul
      ((hquadratic.add ((hregularizer.comp_continuousOn hparametrization).pow 2)).sqrt)).add
      (hdensity.mul ((hforcing.comp_continuousOn hparametrization).add
        (hlaplacian.comp_continuousOn hparametrization)))
  have hsourceMem := memLp_two_of_continuousOn_compact hopen.measurableSet hcompact hsubset hsourceContinuous
  have hpartialContinuous (index : SpatialIndex) : ContinuousOn (withinPartial 0 index corrected) compact :=
    fun point hpoint => (((hcorrectedC1 point hpoint).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace 0) one_ne_zero hpoint.2).clm_apply
        continuousWithinAt_const).mono inter_subset_right
  have hgradientMem (index : SpatialIndex) : MemLp (withinPartial 0 index corrected) 2 (volume.restrict region) :=
    memLp_two_of_continuousOn_compact hopen.measurableSet hcompact hsubset (hpartialContinuous index)
  have hgradientReflected (index : SpatialIndex) :=
    (memLp_gradientExtension_norm_sq_on_ball 0 index radius patch.base patch.base_normal
      (fun index => withinPartial 0 index corrected) (hgradientMem index)).choose
  let : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsubset).trans_lt hcompact.measure_lt_top⟩
  have hprincipalContinuous : ContinuousOn principal compact := by
    apply continuousOn_pi.2
    intro row
    apply continuousOn_pi.2
    intro column
    exact ((tensorEntryMap column row).continuous.comp_continuousOn
      (fun point hpoint => ((weightedInverseMetric_contDiffWithinAt (hmetric point hpoint)
        (hpositive point hpoint).det_pos).continuousWithinAt).mono inter_subset_right))
  have hflux (column : SpatialIndex) : IntegrableOn
      (fun point => ∑ row, principal point row column * withinPartial 0 row corrected point) region volume := by
    have hcontinuous : ContinuousOn
        (fun point => ∑ row, principal point row column * withinPartial 0 row corrected point) compact :=
      continuousOn_finsetSum _ (fun row _ =>
        (((continuousOn_pi.mp (continuousOn_pi.mp hprincipalContinuous row)) column).mul
          (hpartialContinuous row)))
    exact (memLp_two_of_continuousOn_compact hopen.measurableSet hcompact hsubset hcontinuous).integrable (by norm_num)
  apply localWeakSol_reflected_of_local_residual 0 radius patch.base patch.base_normal
    principal (fun index => withinPartial 0 index corrected) corrected source operator
    (fun point hpoint row column => congrArg (fun matrix : CovariantTensor => matrix row column) (hoperator point hpoint))
    htransport hzeroth hgradientReflected hflux (hsourceMem.integrable (by norm_num))
  intro test htest hsupport htestSubset
  have hzero := (patch.corrected_residual_of_raw_boundary_residual radius hradiusPatch function coefficient
    regularizer forcing lift hfunction hlift hliftNeumann test htest hsupport htestSubset
    (hraw test htest hsupport htestSubset)).2
  have hpartial (index : SpatialIndex) (point : SpatialPoint)
      (hpoint : point ∈ upperHalfSpace (0 : SpatialIndex)) :
      partialD index corrected point = withinPartial 0 index corrected point := by
    rw [withinPartial_eq_partialDerivative 0 index corrected (show 0 < point 0 from hpoint)]
    rfl
  have hequal : ∀ point ∈ upperHalfSpace (0 : SpatialIndex),
      coordinateWeakResidual principal (fun index => partialD index corrected) source test point =
        coordinateWeakResidual principal (fun index => withinPartial 0 index corrected) source test point := by
    intro point hpoint
    simp only [coordinateWeakResidual, hpartial _ point hpoint]
  exact (setIntegral_congr_fun (measurableSet_upperHalfSpace 0) hequal).symm.trans hzero

end

end JSPPenrose.BoundaryScalarPatch
