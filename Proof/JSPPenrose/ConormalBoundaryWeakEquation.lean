module

public import JSPPenrose.ConormalBoundaryTestForm

/-!
The original homogeneous conormal equation gives a genuine upper-half-ball
weak equation in the supplied coordinates. Tests can meet the physical
boundary, and the source carries the original metric volume density.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ConormalBoundaryPatch

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
  Matrix.Norms.Elementwise
open JSPPenrose.NeumannReflection JSPPenrose.ManifoldMixedGraph
open EllipticPdes.Sobolev EllipticPdes.Embedding

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance conormalWeakMeasurableSpace : MeasurableSpace M := borel M
local instance conormalWeakBorelSpace : BorelSpace M := ⟨rfl⟩

def weightedPrincipal (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (weight : M → ℝ) : TensorField :=
  fun point => Real.sqrt (patch.regularityMetric data point).det •
    patch.principalMatrix data tensor weight point

def weightedSource (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    (source : M → ℝ) : SpatialPoint → ℝ :=
  fun point => Real.sqrt (patch.regularityMetric data point).det *
    source (patch.coordinates.parametrization point)

theorem weightedSource_memLp (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    (source : M → ℝ) (hsource : Continuous source)
    {radius : ℝ} (hpatch : radius < patch.radius) :
    MemLp (patch.weightedSource data source) 2
      (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) := by
  let compact := closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  have hcompact : IsCompact compact := (isCompact_closedBall patch.base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have htarget : compact ⊆ patch.coordinates.target := by
    intro point hpoint
    refine ⟨closedBall_subset_closedBall hpatch.le hpoint.1, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hpoint.2
  have hdensity : ContinuousOn (fun point => Real.sqrt (patch.regularityMetric data point).det) compact :=
    (show Continuous (fun tensor : CovariantTensor => Real.sqrt tensor.det) from
      continuous_id.matrix_det.sqrt).comp_continuousOn
        (patch.regularityMetric_continuousOn data (hpatch.le.trans patch.radius_le_outerRadius))
  exact WeakRegularizedSource.memLp_of_continuousOn_compact
    (isOpen_openUpperHalfBall (0 : SpatialIndex) patch.base radius).measurableSet hcompact
    (fun point hpoint => ⟨ball_subset_closedBall hpoint.1, (show (0 : ℝ) < point 0 from hpoint.2).le⟩)
    (hdensity.mul (hsource.comp_continuousOn
      (patch.coordinates.parametrization_smooth.continuousOn.mono htarget))) 2

set_option linter.unusedVariables false in
theorem integral_source_boundaryTest (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    (endChart : AsymptoticEnd M) {domain : Set M} (hdomain : MeasurableSet domain)
    (source : M → ℝ) (hsource : Continuous source)
    {radius : ℝ} (hpatch : radius ≤ patch.radius)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (hball : tsupport test ⊆ ball patch.base radius)
    (hinside : patch.coordinates.parametrization '' (tsupport test ∩ range (𝓡∂ 3)) ⊆ domain) :
    (∫ point in domain, source point * patch.boundaryTestLift test point ∂data.volume) =
      ∫ point in openUpperHalfBall (0 : SpatialIndex) patch.base radius,
        patch.weightedSource data source point * test point := by
  have hsupportDomain : tsupport (patch.boundaryTestLift test) ⊆ domain :=
    (patch.boundaryTestLift_tsupport_subset test hsupport
      (hball.trans (ball_subset_ball hpatch))).trans hinside
  have hglobalZero : ∀ point, point ∉ domain → source point * patch.boundaryTestLift test point = 0 := by
    intro point hpoint
    rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsupportDomain h)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hglobalZero]
  have hpatchZero : ∀ point, point ∉ patch.coordinates.domain →
      source point * patch.boundaryTestLift test point = 0 := by
    intro point hpoint
    simp only [boundaryTestLift, indicator_of_notMem hpoint, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hpatchZero]
  have hcontinuous : ContinuousOn (fun point => source (patch.coordinates.parametrization point) * test point)
      patch.openCoordinateRegion :=
    (hsource.comp_continuousOn (patch.coordinates.parametrization_smooth.continuousOn.mono
      (show patch.openCoordinateRegion ⊆ patch.coordinates.target from
        fun point hpoint => ⟨ball_subset_closedBall hpoint.1, hpoint.2⟩))).mul htest.continuous.continuousOn
  have htransport : (∫ point in patch.coordinates.domain,
      source point * patch.boundaryTestLift test point ∂data.volume) =
      ∫ point in patch.openCoordinateRegion, patch.weightedSource data source point * test point := by
    calc
      _ = ∫ point in patch.coordinates.domain,
          (fun coordinate => source (patch.coordinates.parametrization coordinate) * test coordinate)
            (patch.coordinates.coordinate point) ∂data.volume := by
        apply setIntegral_congr_fun patch.coordinates.domain_open.measurableSet
        intro point hpoint
        change source point * patch.boundaryTestLift test point =
          source (patch.coordinates.parametrization (patch.coordinates.coordinate point)) *
            test (patch.coordinates.coordinate point)
        simp only [Function.comp_apply, patch.boundaryTestLift_eq_on_domain test hpoint,
          patch.coordinates.parametrization_coordinate point hpoint]
      _ = _ := (patch.integral_volumeDensity data endChart _
        (patch.aestronglyMeasurable_coordinateVolume_of_continuousOn data endChart hcontinuous)).trans (by
          apply integral_congr_ae
          exact Eventually.of_forall fun point => (mul_assoc _ _ _).symm)
  rw [htransport]
  have hsubset : openUpperHalfBall (0 : SpatialIndex) patch.base radius ⊆ patch.openCoordinateRegion := by
    intro point hpoint
    refine ⟨ball_subset_ball hpatch hpoint.1, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (show (0 : ℝ) < point 0 from hpoint.2).le
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point (0 : SpatialIndex) ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using SmoothInitialData.coordinateBoundary_volume_zero
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero patch.openCoordinateRegion_measurable.nullMeasurableSet hsubset
  filter_upwards [hnonzero] with point hnormal hpoint
  have hnonnegative : 0 ≤ point 0 := by
    have h := hpoint.1.2
    rwa [range_modelWithCornersEuclideanHalfSpace] at h
  have hpositive : 0 < point 0 := lt_of_le_of_ne hnonnegative (Ne.symm hnormal)
  have hzero : test point = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hpoint.2 ⟨hball h, hpositive⟩)
  rw [hzero, mul_zero]

theorem neumann_weak_equation_of_intrinsic (patch : ConormalBoundaryPatch M)
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    {domain : Set M} (hdomain : MeasurableSet domain) (hcompact : IsCompact (closure domain))
    (coefficient : IntrinsicWeightedCoefficient data domain)
    (htensor : ContMDiff (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) point (coefficient.tensor point)))
    (hweight : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient.weight)
    {radius : ℝ} (hradius : 0 < radius) (hpatch : radius < patch.radius)
    (hinside : ∀ point ∈ closedBall patch.base radius ∩ range (𝓡∂ 3),
      patch.coordinates.parametrization point ∈ domain)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
      H1amb (openUpperHalfBall (0 : SpatialIndex) patch.base radius))
    (hpartial : ∀ (generator : EnergyGenerator data domain hcompact) (direction : SpatialIndex),
      (localGraph (generator : IntrinsicH1 data domain hcompact) direction.succ : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)]
          partialD direction ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘
            patch.coordinates.parametrization))
    (source : M → ℝ) (hsource : Continuous source) (value : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : EnergyGenerator data domain hcompact,
      coefficient.form hcompact value test = ∫ point in domain,
        source point * (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) :
    MemLp (patch.weightedSource data source) 2
      (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) ∧
      ∀ test : SpatialPoint → ℝ, IsTest (ball patch.base radius) test →
        (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          ∫ point in openUpperHalfBall (0 : SpatialIndex) patch.base radius,
            patch.weightedPrincipal data coefficient.tensor coefficient.weight point row column *
              localGraph value row.succ point * partialD column test point) =
          ∫ point in openUpperHalfBall (0 : SpatialIndex) patch.base radius,
            patch.weightedSource data source point * test point := by
  refine ⟨patch.weightedSource_memLp data source hsource hpatch, ?_⟩
  intro test htest
  have htestDomain : patch.coordinates.parametrization '' (tsupport test ∩ range (𝓡∂ 3)) ⊆ domain := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact hinside point ⟨ball_subset_closedBall (htest.2.2 hpoint.1), hpoint.2⟩
  let generator : EnergyGenerator data domain hcompact := patch.boundaryTestGenerator test htest.1 htest.2.1
    (htest.2.2.trans (ball_subset_ball hpatch.le)) htestDomain
  have hform := patch.weightedForm_boundaryTest data endChart hcompact coefficient htensor hweight hradius hpatch
    localGraph hpartial test htest.1 htest.2.1 htest.2.2 htestDomain value
  have hsourceIntegral := patch.integral_source_boundaryTest data endChart hdomain source hsource hpatch.le
    test htest.1 htest.2.1 htest.2.2 htestDomain
  calc
    _ = coefficient.form hcompact value generator := by
      simpa only [weightedPrincipal, Matrix.smul_apply, smul_eq_mul] using hform.symm
    _ = _ := (hequation generator).trans hsourceIntegral

end

end JSPPenrose.ConormalBoundaryPatch
