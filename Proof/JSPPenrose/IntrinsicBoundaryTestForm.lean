module

public import JSPPenrose.IntrinsicBoundaryH1Coordinates
public import JSPPenrose.IntrinsicLocalSourceIdentity
public import JSPPenrose.BoundaryCoordinateTestPairing
public import JSPPenrose.CoordinateRegularizedNormDerivative

/-!
The completed intrinsic Dirichlet form tested by an actual smooth
boundary-coordinate lift. The test may meet the physical boundary.
Weak derivative uniqueness identifies the completed coordinate gradient
on the strict upper half-ball. The normal face has zero bulk volume.

The proof extends the smooth-generator integral identity by continuity.
Its hypotheses use the actual local H1 graph and measure-controlled
value representative. No completed Dirichlet-form identity is assumed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
  Matrix.Norms.Elementwise
open EllipticPdes.Sobolev
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance boundaryTestFormMeasurableSpace : MeasurableSpace M := borel M
local instance boundaryTestFormBorelSpace : BorelSpace M := ⟨rfl⟩

theorem IntrinsicH1.dirichletForm_boundaryTest
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (patch : BoundaryScalarPatch data) (endChart : AsymptoticEnd M)
    (radius : ℝ) (hradius : 0 < radius) (hradiusPatch : radius ≤ patch.radius)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse patch.coordinates.parametrization
      (openUpperHalfBall (0 : SpatialIndex) patch.base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse
      (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) ≤
        measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
      H1amb (openUpperHalfBall (0 : SpatialIndex) patch.base radius))
    (hgraph : ∀ value, localGraph value ∈ W12
      (openUpperHalfBall (0 : SpatialIndex) patch.base radius))
    (hvalue : ∀ value, (localGraph value 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)]
        (IntrinsicH1.valueMap data hcompact value : M → ℝ) ∘ patch.coordinates.parametrization)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (htestBall : tsupport test ⊆ ball patch.base radius)
    (hdomain : patch.coordinates.parametrization '' (tsupport test ∩ range (𝓡∂ 3)) ⊆ domain)
    (function : IntrinsicH1 data domain hcompact) :
    IntrinsicH1.dirichletForm data hcompact function
      ((show EnergyGenerator data domain hcompact from
          patch.boundaryTestGenerator test htest hsupport
            (htestBall.trans (ball_subset_ball hradiusPatch)) hdomain) :
              IntrinsicH1 data domain hcompact) =
      ∫ point in openUpperHalfBall (0 : SpatialIndex) patch.base radius,
        Real.sqrt (patch.regularityMetric point).det *
          inner ℝ (coordinatePrincipal patch.regularityMetric point
            (coordinateGradientMap (openUpperHalfBall (0 : SpatialIndex) patch.base radius)
              (localGraph function) point)) (gradient test point) := by
  let region := openUpperHalfBall (0 : SpatialIndex) patch.base radius
  let compact := closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let measure := volume.restrict region
  let coefficient := coordinatePrincipal patch.regularityMetric
  let density := fun point => Real.sqrt (patch.regularityMetric point).det
  let testVector := fun point => density point • coefficient point (gradient test point)
  let testGenerator : EnergyGenerator data domain hcompact :=
    patch.boundaryTestGenerator test htest hsupport
      (htestBall.trans (ball_subset_ball hradiusPatch)) hdomain
  let gradientMap := (coordinateGradientMap region).comp localGraph
  have hopen : IsOpen region := isOpen_openUpperHalfBall 0 patch.base radius
  have hregion : MeasurableSet region := hopen.measurableSet
  have hsubset : region ⊆ compact := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point (0 : SpatialIndex)
    exact (show 0 < point (0 : SpatialIndex) from hpoint.2).le
  have hclosed : IsCompact compact := (isCompact_closedBall patch.base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous)
  obtain ⟨hmetricSmooth, hmetricPositive⟩ := patch.regularityMetric_smooth_and_positive hradiusPatch
  have hmetric : ContinuousOn patch.regularityMetric compact :=
    fun point hpoint => ((hmetricSmooth point hpoint).continuousWithinAt).mono inter_subset_right
  have hinverseMetric : ContinuousOn (fun point => (patch.regularityMetric point)⁻¹) compact :=
    tensorInverse_continuousOn hmetric (fun point hpoint => (hmetricPositive point hpoint).det_pos.ne')
  have hcoefficientContinuous : ContinuousOn coefficient compact :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn hinverseMetric
  have hdensityContinuous : ContinuousOn density compact := by
    have hdet : Continuous (fun matrix : CovariantTensor => Real.sqrt matrix.det) :=
      continuous_id.matrix_det.sqrt
    exact hdet.comp_continuousOn hmetric
  have hgradientContinuous : Continuous (gradient test) := by
    change Continuous (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderiv ℝ test point))
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp
      (htest.continuous_fderiv (by simp))
  have htestVectorContinuous : ContinuousOn testVector compact :=
    hdensityContinuous.smul (hcoefficientContinuous.clm_apply hgradientContinuous.continuousOn)
  have htestVectorLp : MemLp testVector 2 measure :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hregion hclosed hsubset htestVectorContinuous 2
  let testClass := htestVectorLp.toLp testVector
  let coordinateForm := fun value : IntrinsicH1 data domain hcompact =>
    inner ℝ testClass (gradientMap value)
  have hcoordinateContinuous : Continuous coordinateForm :=
    continuous_const.inner gradientMap.continuous
  have hformula (value : IntrinsicH1 data domain hcompact) :
      coordinateForm value = ∫ point in region, density point *
        inner ℝ (coefficient point (gradientMap value point)) (gradient test point) := by
    change inner ℝ testClass (gradientMap value) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [htestVectorLp.coeFn_toLp, ae_restrict_mem hregion] with point htestPoint hpoint
    rw [htestPoint]
    change inner ℝ (density point • coefficient point (gradient test point))
      (gradientMap value point) = _
    rw [real_inner_smul_left]
    have hsymm : (coefficient point : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric :=
      coordinatePrincipal_symmetric (hmetricPositive point (hsubset hpoint))
    have hpair : inner ℝ (coefficient point (gradient test point)) (gradientMap value point) =
        inner ℝ (gradient test point) (coefficient point (gradientMap value point)) :=
      hsymm (gradient test point) (gradientMap value point)
    have hcomm : inner ℝ (gradient test point) (coefficient point (gradientMap value point)) =
        inner ℝ (coefficient point (gradientMap value point)) (gradient test point) :=
      real_inner_comm _ _
    exact congrArg (fun scalar : ℝ => density point * scalar) (hpair.trans hcomm)
  have hformEquality (value : IntrinsicH1 data domain hcompact) :
      IntrinsicH1.dirichletForm data hcompact value testGenerator = coordinateForm value := by
    refine UniformSpace.Completion.induction_on value
      (isClosed_eq (by fun_prop) hcoordinateContinuous) ?_
    intro generator
    let scalar : M → ℝ := EnergyGenerator.toSmooth data hcompact generator
    have hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar :=
      (EnergyGenerator.toSmooth data hcompact generator).property.1
    have hquasi : QuasiMeasurePreserving inverse measure data.volume :=
      ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
    have hpullvalue := hquasi.ae_eq_comp (EnergyGenerator.valueLp_ae data hcompact generator)
    have hlocalvalue := hvalue (generator : IntrinsicH1 data domain hcompact)
    rw [IntrinsicH1.valueMap_coe] at hlocalvalue
    have hscalarValue : (localGraph (generator : IntrinsicH1 data domain hcompact) 0 : SpatialPoint → ℝ)
        =ᵐ[measure] scalar ∘ patch.coordinates.parametrization := by
      filter_upwards [hlocalvalue, hpullvalue, ae_restrict_mem hregion] with point hlocal hglobal hpoint
      rw [hlocal]
      change EnergyGenerator.valueLp data hcompact generator (patch.coordinates.parametrization point) = _
      have hglobal' : EnergyGenerator.valueLp data hcompact generator (inverse point) =
          scalar (inverse point) := hglobal
      rwa [hinverseEq hpoint] at hglobal'
    have hcoordinate : ContDiffOn ℝ 1 (scalar ∘ patch.coordinates.parametrization) region := by
      intro point hpoint
      have htarget := patch.mem_interiorCoordinateChart_target hradiusPatch
        (show point ∈ closedBall patch.base radius ∩ upperHalfSpace (0 : SpatialIndex) from
          ⟨ball_subset_closedBall hpoint.1, hpoint.2⟩)
      have hsmooth := patch.interiorCoordinateChart.scalar_contDiffAt scalar hscalar htarget
      rw [patch.interiorCoordinateChart_inverse] at hsmooth
      exact (hsmooth.of_le (by norm_num : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))).contDiffWithinAt
    have hpartials := coordinate_partials_eq_of_mem_W12 hopen
      (localGraph (generator : IntrinsicH1 data domain hcompact)) (hgraph _) _ hcoordinate hscalarValue
    have hgradient : (gradientMap (generator : IntrinsicH1 data domain hcompact) :
        SpatialPoint → SpatialPoint) =ᵐ[measure] gradient (scalar ∘ patch.coordinates.parametrization) := by
      filter_upwards [coordinateGradientMap_ae region (localGraph (generator : IntrinsicH1 data domain hcompact)),
        ae_all_iff.mpr hpartials] with point hvector hpartial
      change (coordinateGradientMap region (localGraph (generator : IntrinsicH1 data domain hcompact)) :
          SpatialPoint → SpatialPoint) point = _
      rw [hvector]
      ext direction
      exact (hpartial direction).trans (gradient_coordinate_apply _ _ direction).symm
    have hsmaller : region ⊆ patch.openCoordinateRegion := by
      intro point hpoint
      refine ⟨ball_subset_ball hradiusPatch hpoint.1, ?_⟩
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (show 0 < point (0 : SpatialIndex) from hpoint.2).le
    have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point (0 : SpatialIndex) ≠ 0 := by
      apply ae_iff.mpr
      simpa only [not_not] using SmoothInitialData.coordinateBoundary_volume_zero
    have houtside : ∀ᵐ point : SpatialPoint ∂volume,
        point ∈ patch.openCoordinateRegion \ region →
          density point * inner ℝ
            (coefficient point (gradient (scalar ∘ patch.coordinates.parametrization) point))
            (gradient test point) = 0 := by
      filter_upwards [hnonzero] with point hnormal hpoint
      have hnonnegative : 0 ≤ point (0 : SpatialIndex) := by
        have hrange := hpoint.1.2
        rwa [range_modelWithCornersEuclideanHalfSpace] at hrange
      have hpositive : 0 < point (0 : SpatialIndex) :=
        lt_of_le_of_ne hnonnegative (Ne.symm hnormal)
      have hnotball : point ∉ ball patch.base radius :=
        fun hball => hpoint.2 ⟨hball, hpositive⟩
      have hnotSupport : point ∉ tsupport test := fun hsupport => hnotball (htestBall hsupport)
      have hzero : gradient test point = 0 := by
        unfold gradient
        rw [fderiv_of_notMem_tsupport ℝ hnotSupport, map_zero]
      rw [hzero, inner_zero_right, mul_zero]
    rw [patch.generator_dirichletForm_boundaryTest endChart hcompact generator test htest hsupport
      (htestBall.trans (ball_subset_ball hradiusPatch)) hdomain, hformula]
    calc
      (∫ point in patch.openCoordinateRegion, density point *
          inner ℝ (coefficient point (gradient (scalar ∘ patch.coordinates.parametrization) point))
            (gradient test point)) =
        ∫ point in region, density point *
          inner ℝ (coefficient point (gradient (scalar ∘ patch.coordinates.parametrization) point))
            (gradient test point) :=
        setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          patch.openCoordinateRegion_measurable.nullMeasurableSet hsmaller houtside
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hgradient] with point hpoint
        change density point *
            inner ℝ (coefficient point (gradient (scalar ∘ patch.coordinates.parametrization) point))
              (gradient test point) =
          density point * inner ℝ
            (coefficient point (gradientMap (generator : IntrinsicH1 data domain hcompact) point))
            (gradient test point)
        rw [hpoint]
  exact (hformEquality function).trans (hformula function)

end

end JSPPenrose.ManifoldMixedGraph
