module

public import JSPPenrose.BoundaryCoordinateTestLift
public import JSPPenrose.BoundaryCoordinateIntegral

/-!
Compactly supported tests in the boundary-coordinate ball lift to
actual smooth manifold generators. Bulk source and Dirichlet pairings
use the sheared metric density. Gradient pullback is needed only on
the strict upper side; the coordinate normal face is Lebesgue-null.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryScalarPatch

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
  Matrix.Norms.Elementwise
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M}

local instance boundaryCoordinatePairingMeasurableSpace : MeasurableSpace M := borel M
local instance boundaryCoordinatePairingBorelSpace : BorelSpace M := ⟨rfl⟩

theorem boundaryTestLift_gradient_pullback (patch : BoundaryScalarPatch data)
    (test : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ ball patch.base patch.radius ∩ upperHalfSpace (0 : SpatialIndex)) :
    gradient (patch.boundaryTestLift test ∘ patch.coordinates.parametrization) point =
      gradient test point := by
  have hopen : IsOpen (upperHalfSpace (0 : SpatialIndex)) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous
  have hlocal : patch.boundaryTestLift test ∘ patch.coordinates.parametrization =ᶠ[𝓝 point] test := by
    filter_upwards [(isOpen_ball.inter hopen).mem_nhds hpoint] with other hother
    apply patch.boundaryTestLift_pullback test hother.1
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (show 0 < other (0 : SpatialIndex) from hother.2).le
  unfold gradient
  rw [hlocal.fderiv_eq]

theorem integral_boundaryTestLift (patch : BoundaryScalarPatch data) (endChart : AsymptoticEnd M)
    (source : M → ℝ) (test : SpatialPoint → ℝ)
    (hmeasurable : AEStronglyMeasurable
      (fun point => source (patch.coordinates.parametrization point) * test point)
      patch.coordinateVolume) :
    (∫ point, source point * patch.boundaryTestLift test point ∂data.volume) =
      ∫ point in patch.openCoordinateRegion,
        Real.sqrt (patch.regularityMetric point).det *
          source (patch.coordinates.parametrization point) * test point := by
  have hzero : ∀ point, point ∉ patch.coordinates.domain →
      source point * patch.boundaryTestLift test point = 0 := by
    intro point hpoint
    simp only [boundaryTestLift, indicator_of_notMem hpoint, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  calc
    _ = ∫ point in patch.coordinates.domain,
        (fun coordinate => source (patch.coordinates.parametrization coordinate) * test coordinate)
          (patch.coordinates.coordinate point) ∂data.volume := by
      apply setIntegral_congr_fun patch.coordinates.domain_open.measurableSet
      intro point hpoint
      change source point * patch.boundaryTestLift test point =
        source (patch.coordinates.parametrization (patch.coordinates.coordinate point)) *
          test (patch.coordinates.coordinate point)
      rw [patch.coordinates.parametrization_coordinate point hpoint,
        patch.boundaryTestLift_eq_on_domain test hpoint]
      rfl
    _ = ∫ point in patch.openCoordinateRegion, Real.sqrt (patch.regularityMetric point).det *
        (source (patch.coordinates.parametrization point) * test point) :=
      patch.integral_volumeDensity endChart _ hmeasurable
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun point => (mul_assoc _ _ _).symm

theorem generator_dirichletForm_boundaryTest
    (patch : BoundaryScalarPatch data) (endChart : AsymptoticEnd M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (generator : ManifoldMixedGraph.EnergyGenerator data domain hcompact)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (hball : tsupport test ⊆ ball patch.base patch.radius)
    (hdomain : patch.coordinates.parametrization '' (tsupport test ∩ range (𝓡∂ 3)) ⊆ domain) :
    ManifoldMixedGraph.IntrinsicH1.dirichletForm data hcompact
      (generator : ManifoldMixedGraph.IntrinsicH1 data domain hcompact)
      ((show ManifoldMixedGraph.EnergyGenerator data domain hcompact from
          patch.boundaryTestGenerator test htest hsupport hball hdomain) :
        ManifoldMixedGraph.IntrinsicH1 data domain hcompact) =
      ∫ point in patch.openCoordinateRegion, Real.sqrt (patch.regularityMetric point).det *
        inner ℝ (coordinatePrincipal patch.regularityMetric point
          (gradient ((ManifoldMixedGraph.EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘
            patch.coordinates.parametrization) point)) (gradient test point) := by
  let first : M → ℝ := ManifoldMixedGraph.EnergyGenerator.toSmooth data hcompact generator
  let second : M → ℝ := patch.boundaryTestLift test
  have hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first :=
    (ManifoldMixedGraph.EnergyGenerator.toSmooth data hcompact generator).property.1
  have hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second :=
    patch.boundaryTestLift_contMDiff test htest hsupport hball
  have hsupportDomain : tsupport second ⊆ patch.coordinates.domain := by
    intro point hpoint
    obtain ⟨coordinate, hcoordinate, rfl⟩ :=
      patch.boundaryTestLift_tsupport_subset test hsupport hball hpoint
    exact patch.parametrization_mem_domain_of_mem_open_ball (hball hcoordinate.1) hcoordinate.2
  have hzero : ∀ point, point ∉ patch.coordinates.domain →
      ManifoldMixedGraph.scalarGradientPairingDensity data first second point = 0 := by
    intro point hpoint
    have houtside : point ∉ tsupport second := fun hsupport => hpoint (hsupportDomain hsupport)
    have hpairing : point ∉ tsupport
        (ManifoldMixedGraph.scalarGradientPairingDensity data second first) := by
      intro hsupport
      exact houtside (ManifoldMixedGraph.scalarGradientPairingDensity_support data second first hsupport)
    have hvalue : ManifoldMixedGraph.scalarGradientPairingDensity data second first point = 0 :=
      image_eq_zero_of_notMem_tsupport hpairing
    simpa only [ManifoldMixedGraph.scalarGradientPairingDensity, data.metric.symm] using hvalue
  rw [ManifoldMixedGraph.IntrinsicH1.dirichletForm_coe]
  change (∫ point, ManifoldMixedGraph.scalarGradientPairingDensity data first second point ∂data.volume) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    patch.integral_gradient_pairing_coordinates endChart first second hfirst hsecond]
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point (0 : SpatialIndex) ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using SmoothInitialData.coordinateBoundary_volume_zero
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem patch.openCoordinateRegion_measurable,
    ae_restrict_of_ae hnonzero] with point hpoint hzero
  have hpositive : 0 < point (0 : SpatialIndex) := by
    have hnonnegative : 0 ≤ point (0 : SpatialIndex) := by
      have hrange := hpoint.2
      rwa [range_modelWithCornersEuclideanHalfSpace] at hrange
    exact lt_of_le_of_ne hnonnegative (Ne.symm hzero)
  have hpullback := patch.boundaryTestLift_gradient_pullback test
    (show point ∈ ball patch.base patch.radius ∩ upperHalfSpace (0 : SpatialIndex) from
      ⟨hpoint.1, hpositive⟩)
  change Real.sqrt (patch.regularityMetric point).det *
      inner ℝ (coordinatePrincipal patch.regularityMetric point
        (gradient (first ∘ patch.coordinates.parametrization) point))
        (gradient (patch.boundaryTestLift test ∘ patch.coordinates.parametrization) point) =
    Real.sqrt (patch.regularityMetric point).det *
      inner ℝ (coordinatePrincipal patch.regularityMetric point
        (gradient (first ∘ patch.coordinates.parametrization) point)) (gradient test point)
  rw [hpullback]

end

end JSPPenrose.BoundaryScalarPatch
