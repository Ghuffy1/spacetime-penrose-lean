module

public import JSPPenrose.CoordinateTestLift

/-!
Exact change-of-volume identities for compactly supported coordinate
tests. The form identity is proved for smooth intrinsic generators.
Extension to completed intrinsic H1 functions is a separate theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance coordinateTestPairingMeasurableSpace : MeasurableSpace M := borel M
local instance coordinateTestPairingBorelSpace : BorelSpace M := ⟨rfl⟩

theorem integral_coordinateTestLift (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (source : M → ℝ) (test : SpatialPoint → ℝ)
    (hmeasurable : AEStronglyMeasurable
      (fun point => source (chart.chart.symm point) * test point)
      (chart.coordinateVolume data)) :
    (∫ point, source point * chart.coordinateTestLift test point ∂data.volume) =
      ∫ point in chart.chart.target,
        chart.volumeDensity data point * source (chart.chart.symm point) * test point := by
  have hzero : ∀ point, point ∉ chart.chart.source →
      source point * chart.coordinateTestLift test point = 0 := by
    intro point hpoint
    simp only [coordinateTestLift, indicator_of_notMem hpoint, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  calc
    _ = ∫ point in chart.chart.source,
        (fun coordinate => source (chart.chart.symm coordinate) * test coordinate)
          (chart.chart point) ∂data.volume := by
      apply setIntegral_congr_fun chart.chart.open_source.measurableSet
      intro point hpoint
      change source point * chart.coordinateTestLift test point =
        source (chart.chart.symm (chart.chart point)) * test (chart.chart point)
      rw [chart.chart.left_inv hpoint, chart.coordinateTestLift_eq_on_source test hpoint]
      rfl
    _ = ∫ point in chart.chart.target, chart.volumeDensity data point *
        (source (chart.chart.symm point) * test point) :=
      chart.integral_volumeDensity data hinterior _ hmeasurable
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun point => (mul_assoc _ _ _).symm

theorem generator_dirichletForm_coordinateTest (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (generator : ManifoldMixedGraph.EnergyGenerator data domain hcompact)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (htarget : tsupport test ⊆ chart.chart.target)
    (hdomain : chart.chart.symm '' tsupport test ⊆ domain) :
    ManifoldMixedGraph.IntrinsicH1.dirichletForm data hcompact
      (generator : ManifoldMixedGraph.IntrinsicH1 data domain hcompact)
      ((show ManifoldMixedGraph.EnergyGenerator data domain hcompact from
          chart.coordinateTestGenerator test htest hsupport htarget hdomain) :
        ManifoldMixedGraph.IntrinsicH1 data domain hcompact) =
      ∫ point in chart.chart.target, chart.volumeDensity data point *
        inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point
          (gradient ((ManifoldMixedGraph.EnergyGenerator.toSmooth data hcompact generator :
            M → ℝ) ∘ chart.chart.symm) point)) (gradient test point) := by
  let first : M → ℝ := ManifoldMixedGraph.EnergyGenerator.toSmooth data hcompact generator
  let second : M → ℝ := chart.coordinateTestLift test
  have hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first :=
    (ManifoldMixedGraph.EnergyGenerator.toSmooth data hcompact generator).property.1
  have hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second :=
    chart.coordinateTestLift_contMDiff test htest hsupport htarget
  have hsupportSource : tsupport second ⊆ chart.chart.source := by
    intro point hpoint
    obtain ⟨coordinate, hcoordinate, rfl⟩ :=
      chart.coordinateTestLift_tsupport_subset test hsupport htarget hpoint
    exact chart.chart.map_target (htarget hcoordinate)
  have hzero : ∀ point, point ∉ chart.chart.source →
      ManifoldMixedGraph.scalarGradientPairingDensity data first second point = 0 := by
    intro point hpoint
    have houtside : point ∉ tsupport second := fun hsupport => hpoint (hsupportSource hsupport)
    have hpairing : point ∉ tsupport
        (ManifoldMixedGraph.scalarGradientPairingDensity data second first) := by
      intro hsupport
      exact houtside (ManifoldMixedGraph.scalarGradientPairingDensity_support data second first hsupport)
    have hvalue : ManifoldMixedGraph.scalarGradientPairingDensity data second first point = 0 :=
      image_eq_zero_of_notMem_tsupport hpairing
    simpa only [ManifoldMixedGraph.scalarGradientPairingDensity, data.metric.symm] using hvalue
  rw [ManifoldMixedGraph.IntrinsicH1.dirichletForm_coe]
  change (∫ point, ManifoldMixedGraph.scalarGradientPairingDensity data first second point
    ∂data.volume) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    chart.integral_gradient_pairing_coordinates data hinterior first second hfirst hsecond]
  apply setIntegral_congr_fun chart.chart.open_target.measurableSet
  intro point hpoint
  change chart.volumeDensity data point *
      inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point
        (gradient (first ∘ chart.chart.symm) point))
        (gradient (chart.coordinateTestLift test ∘ chart.chart.symm) point) =
    chart.volumeDensity data point *
      inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point
        (gradient (first ∘ chart.chart.symm) point)) (gradient test point)
  rw [chart.coordinateTestLift_gradient_pullback test hpoint]

end

end JSPPenrose.SmoothCoordinateChart
