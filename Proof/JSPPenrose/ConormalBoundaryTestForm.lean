module

public import JSPPenrose.ConormalBoundaryIntegral
public import JSPPenrose.ConormalCoordinatePrincipal
public import JSPPenrose.ConormalH1Coordinates
public import JSPPenrose.IntrinsicWeightedForm
public import JSPPenrose.CoordinateRegularizedNormDerivative

/-!
The completed weighted intrinsic form has the actual density-weighted
coefficient expression against each lifted boundary test. The proof first
uses smooth generators and then continuity on the original H1 completion.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ConormalBoundaryPatch

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
  Matrix.Norms.Elementwise
open JSPPenrose.NeumannReflection JSPPenrose.ManifoldMixedGraph
open EllipticPdes.Sobolev

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance conormalFormMeasurableSpace : MeasurableSpace M := borel M
local instance conormalFormBorelSpace : BorelSpace M := ⟨rfl⟩

theorem boundaryTestLift_partialD (patch : ConormalBoundaryPatch M)
    (test : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ openUpperHalfBall (0 : SpatialIndex) patch.base patch.radius)
    (direction : SpatialIndex) :
    partialD direction (patch.boundaryTestLift test ∘ patch.coordinates.parametrization) point =
      partialD direction test point := by
  have hlocal : patch.boundaryTestLift test ∘ patch.coordinates.parametrization =ᶠ[𝓝 point] test := by
    filter_upwards [(isOpen_openUpperHalfBall (0 : SpatialIndex) patch.base patch.radius).mem_nhds hpoint]
      with other hother
    apply patch.boundaryTestLift_pullback test hother.1
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (show (0:ℝ) < other 0 from hother.2).le
  unfold partialD
  rw [hlocal.fderiv_eq]

theorem generator_weightedForm_boundaryTest (patch : ConormalBoundaryPatch M)
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (coefficient : IntrinsicWeightedCoefficient data domain)
    (htensor : ContMDiff (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) point (coefficient.tensor point)))
    (hweight : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient.weight)
    (generator : EnergyGenerator data domain hcompact)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (hball : tsupport test ⊆ ball patch.base patch.radius)
    (hdomain : patch.coordinates.parametrization '' (tsupport test ∩ range (𝓡∂ 3)) ⊆ domain) :
    coefficient.form hcompact (generator : IntrinsicH1 data domain hcompact)
      ((show EnergyGenerator data domain hcompact from
        patch.boundaryTestGenerator test htest hsupport hball hdomain) : IntrinsicH1 data domain hcompact) =
      ∫ point in patch.openCoordinateRegion, Real.sqrt (patch.regularityMetric data point).det *
        (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          patch.principalMatrix data coefficient.tensor coefficient.weight point row column *
            partialD row ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘
              patch.coordinates.parametrization) point * partialD column test point) := by
  let first : M → ℝ := EnergyGenerator.toSmooth data hcompact generator
  let second : M → ℝ := patch.boundaryTestLift test
  have hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first :=
    (EnergyGenerator.toSmooth data hcompact generator).property.1
  have hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second :=
    patch.boundaryTestLift_contMDiff test htest hsupport hball
  have hsupportDomain : tsupport second ⊆ patch.coordinates.domain := by
    intro point hpoint
    obtain ⟨coordinate, hcoordinate, rfl⟩ := patch.boundaryTestLift_tsupport_subset test hsupport hball hpoint
    exact patch.parametrization_mem_domain_of_mem_open_ball (hball hcoordinate.1) hcoordinate.2
  have hzero : ∀ point, point ∉ patch.coordinates.domain → coefficient.density first second point = 0 := by
    intro point hpoint
    have houtside : point ∉ tsupport second := fun h => hpoint (hsupportDomain h)
    have hgradient : data.gradient second point = 0 := by
      rw [data.gradient_eq_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp houtside)]
      let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      unfold SmoothInitialData.gradient
      simp only [mvfderiv_zero, map_zero]
    simp only [IntrinsicWeightedCoefficient.density, hgradient, map_zero, mul_zero]
  have hdensitySmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (coefficient.density first second) := fun point =>
    (contMDiffAt_const.mul (hweight point)).mul
      (SmoothInitialData.tensorEvaluation_smoothAt (htensor point)
        (data.gradient_smooth (hfirst point)) (data.gradient_smooth (hsecond point)))
  have hcontinuous : ContinuousOn (coefficient.density first second ∘ patch.coordinates.parametrization)
      patch.openCoordinateRegion := hdensitySmooth.continuous.comp_continuousOn
    (patch.coordinates.parametrization_smooth.continuousOn.mono
      (fun point hpoint => ⟨ball_subset_closedBall hpoint.1, hpoint.2⟩))
  rw [coefficient.form_coe]
  change (∫ point, coefficient.density first second point ∂data.volume) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    patch.integral_parametrization data endChart _
      (patch.aestronglyMeasurable_coordinateVolume_of_continuousOn data endChart hcontinuous)]
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point (0 : SpatialIndex) ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using SmoothInitialData.coordinateBoundary_volume_zero
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem patch.openCoordinateRegion_measurable, ae_restrict_of_ae hnonzero]
    with point hpoint hnormal
  have hnonnegative : 0 ≤ point 0 := by
    have h := hpoint.2
    rwa [range_modelWithCornersEuclideanHalfSpace] at h
  have hpositive : 0 < point 0 := lt_of_le_of_ne hnonnegative (Ne.symm hnormal)
  have hpair := patch.principalMatrix_pairing data coefficient.tensor coefficient.weight first second
    hfirst hsecond hpoint hpositive
  change Real.sqrt (patch.regularityMetric data point).det *
    (4 * coefficient.weight (patch.coordinates.parametrization point) *
      coefficient.tensor (patch.coordinates.parametrization point)
        (data.gradient first (patch.coordinates.parametrization point))
        (data.gradient second (patch.coordinates.parametrization point))) = _
  rw [hpair]
  congr 1
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro column _
  rw [patch.boundaryTestLift_partialD test ⟨hpoint.1, hpositive⟩ column]

-- Keep the radius argument available to existing callers.
set_option linter.unusedVariables false in
theorem weightedForm_boundaryTest (patch : ConormalBoundaryPatch M)
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (coefficient : IntrinsicWeightedCoefficient data domain)
    (htensor : ContMDiff (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) point (coefficient.tensor point)))
    (hweight : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient.weight)
    {radius : ℝ} (hradius : 0 < radius) (hpatch : radius < patch.radius)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
      H1amb (openUpperHalfBall (0 : SpatialIndex) patch.base radius))
    (hpartial : ∀ (generator : EnergyGenerator data domain hcompact) (direction : SpatialIndex),
      (localGraph (generator : IntrinsicH1 data domain hcompact) direction.succ : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)]
          partialD direction ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘
            patch.coordinates.parametrization))
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (hball : tsupport test ⊆ ball patch.base radius)
    (hdomain : patch.coordinates.parametrization '' (tsupport test ∩ range (𝓡∂ 3)) ⊆ domain)
    (value : IntrinsicH1 data domain hcompact) :
    coefficient.form hcompact value
      ((show EnergyGenerator data domain hcompact from patch.boundaryTestGenerator test htest hsupport
        (hball.trans (ball_subset_ball hpatch.le)) hdomain) : IntrinsicH1 data domain hcompact) =
      ∑ row : SpatialIndex, ∑ column : SpatialIndex,
        ∫ point in openUpperHalfBall (0 : SpatialIndex) patch.base radius,
          Real.sqrt (patch.regularityMetric data point).det *
            patch.principalMatrix data coefficient.tensor coefficient.weight point row column *
              localGraph value row.succ point * partialD column test point := by
  let region := openUpperHalfBall (0 : SpatialIndex) patch.base radius
  let compact := closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let matrix := patch.principalMatrix data coefficient.tensor coefficient.weight
  let density := fun point => Real.sqrt (patch.regularityMetric data point).det
  let generator : EnergyGenerator data domain hcompact := patch.boundaryTestGenerator test htest hsupport
    (hball.trans (ball_subset_ball hpatch.le)) hdomain
  have hregion : MeasurableSet region := (isOpen_openUpperHalfBall (0 : SpatialIndex) patch.base radius).measurableSet
  have hcompactHalf : IsCompact compact := (isCompact_closedBall patch.base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hsubset : region ⊆ compact := fun point hpoint => ⟨ball_subset_closedBall hpoint.1, (show (0:ℝ) < point 0 from hpoint.2).le⟩
  have hdensity : ContinuousOn density compact :=
    (show Continuous (fun tensor : CovariantTensor => Real.sqrt tensor.det) from
      continuous_id.matrix_det.sqrt).comp_continuousOn
        (patch.regularityMetric_continuousOn data (hpatch.le.trans patch.radius_le_outerRadius))
  let factor (row column : SpatialIndex) (point : SpatialPoint) :=
    density point * matrix point row column * partialD column test point
  have hfactor (row column : SpatialIndex) : MemLp (factor row column) 2 (volume.restrict region) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hregion hcompactHalf hsubset
      ((hdensity.mul (patch.principalMatrix_continuousOn_closedHalfBall data coefficient.tensor coefficient.weight
        htensor hweight hpatch row column)).mul
          (htest.continuous_partialD (by simp) column).continuousOn) 2
  let factorClass (row column : SpatialIndex) := (hfactor row column).toLp (factor row column)
  let component (row : SpatialIndex) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D region) row.succ).comp localGraph
  let coordinateForm := fun input : IntrinsicH1 data domain hcompact =>
    ∑ row : SpatialIndex, ∑ column : SpatialIndex, inner ℝ (component row input) (factorClass row column)
  have hcoordinateContinuous : Continuous coordinateForm := by
    unfold coordinateForm
    fun_prop
  have hformula (input : IntrinsicH1 data domain hcompact) : coordinateForm input =
      ∑ row : SpatialIndex, ∑ column : SpatialIndex,
        ∫ point in region, density point * matrix point row column * localGraph input row.succ point *
          partialD column test point := by
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro column _
    rw [L2.real_inner_eq_integral]
    apply integral_congr_ae
    filter_upwards [(hfactor row column).coeFn_toLp] with point hpoint
    change localGraph input row.succ point * factorClass row column point = _
    rw [hpoint]
    dsimp only [factor]
    ring
  have hequal (input : IntrinsicH1 data domain hcompact) :
      coefficient.form hcompact input generator = coordinateForm input := by
    refine UniformSpace.Completion.induction_on input
      (isClosed_eq (by fun_prop) hcoordinateContinuous) ?_
    intro smooth
    rw [patch.generator_weightedForm_boundaryTest data endChart hcompact coefficient htensor hweight
      smooth test htest hsupport (hball.trans (ball_subset_ball hpatch.le)) hdomain, hformula]
    let scalar := (EnergyGenerator.toSmooth data hcompact smooth : M → ℝ) ∘ patch.coordinates.parametrization
    let integrand := fun point => density point *
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        matrix point row column * partialD row scalar point * partialD column test point)
    have hsmaller : region ⊆ patch.openCoordinateRegion := by
      intro point hpoint
      refine ⟨ball_subset_ball hpatch.le hpoint.1, ?_⟩
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (show (0:ℝ) < point 0 from hpoint.2).le
    have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point (0 : SpatialIndex) ≠ 0 := by
      apply ae_iff.mpr
      simpa only [not_not] using SmoothInitialData.coordinateBoundary_volume_zero
    have houtside : ∀ᵐ point : SpatialPoint ∂volume, point ∈ patch.openCoordinateRegion \ region → integrand point = 0 := by
      filter_upwards [hnonzero] with point hnormal hpoint
      have hnonnegative : 0 ≤ point 0 := by
        have h := hpoint.1.2
        rwa [range_modelWithCornersEuclideanHalfSpace] at h
      have hpositive : 0 < point 0 := lt_of_le_of_ne hnonnegative (Ne.symm hnormal)
      have hnotSupport : point ∉ tsupport test := fun h => hpoint.2 ⟨hball h, hpositive⟩
      have hzero (column : SpatialIndex) : partialD column test point = 0 := by
        simp only [partialD, fderiv_of_notMem_tsupport ℝ hnotSupport, _root_.zero_apply]
      simp only [integrand, hzero, mul_zero, Finset.sum_const_zero]
    change (∫ point in patch.openCoordinateRegion, integrand point) = _
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero patch.openCoordinateRegion_measurable.nullMeasurableSet
      hsmaller houtside]
    have hterm (row column : SpatialIndex) : IntegrableOn
        (fun point => density point * matrix point row column * localGraph smooth row.succ point *
          partialD column test point) region volume := by
      apply ((Lp.memLp (localGraph smooth row.succ)).integrable_mul (hfactor row column)).congr
      exact Eventually.of_forall fun point => by simp only [Pi.mul_apply, factor]; ring
    calc
      (∫ point in region, integrand point) =
          ∫ point in region, ∑ row : SpatialIndex, ∑ column : SpatialIndex,
            density point * matrix point row column * localGraph smooth row.succ point * partialD column test point := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr (hpartial smooth)] with point hpoint
        simp only [integrand, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro row _
        apply Finset.sum_congr rfl
        intro column _
        rw [hpoint row]
        ring
      _ = _ := by
        rw [integral_finsetSum Finset.univ (fun row _ =>
          integrable_finsetSum Finset.univ (fun column _ => hterm row column))]
        apply Finset.sum_congr rfl
        intro row _
        exact integral_finsetSum Finset.univ (fun column _ => hterm row column)
  exact (hequal value).trans (hformula value)

end

end JSPPenrose.ConormalBoundaryPatch
