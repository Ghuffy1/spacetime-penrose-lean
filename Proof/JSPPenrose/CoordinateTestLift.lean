module

public import JSPPenrose.IntrinsicScalarEnergy
public import JSPPenrose.LocalCoordinateIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
A smooth Euclidean test with compact support strictly inside a coordinate
target extends to a genuine smooth manifold generator. Its support is
the inverse image of the coordinate test support, and pulling it back
through the chart recovers the original test.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

def coordinateTestLift (chart : SmoothCoordinateChart M) (test : SpatialPoint → ℝ) : M → ℝ :=
  chart.chart.source.indicator (test ∘ chart.chart)

theorem coordinateTestLift_eq_on_source (chart : SmoothCoordinateChart M) (test : SpatialPoint → ℝ) :
    EqOn (chart.coordinateTestLift test) (test ∘ chart.chart) chart.chart.source := by
  intro point hpoint
  exact indicator_of_mem hpoint _

theorem coordinateTestLift_eventuallyEq (chart : SmoothCoordinateChart M) (test : SpatialPoint → ℝ)
    {point : M} (hpoint : point ∈ chart.chart.source) :
    chart.coordinateTestLift test =ᶠ[𝓝 point] test ∘ chart.chart := by
  filter_upwards [chart.chart.open_source.mem_nhds hpoint] with other hother
  exact chart.coordinateTestLift_eq_on_source test hother

theorem coordinateTestLift_pullback (chart : SmoothCoordinateChart M) (test : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    chart.coordinateTestLift test (chart.chart.symm point) = test point := by
  rw [chart.coordinateTestLift_eq_on_source test (chart.chart.map_target hpoint),
    Function.comp_apply, chart.chart.right_inv hpoint]

theorem coordinateTestLift_support_subset (chart : SmoothCoordinateChart M) (test : SpatialPoint → ℝ)
    (htarget : tsupport test ⊆ chart.chart.target) :
    Function.support (chart.coordinateTestLift test) ⊆ chart.chart.symm '' tsupport test := by
  intro point hpoint
  by_cases hsource : point ∈ chart.chart.source
  · have htest : chart.chart point ∈ tsupport test := by
      apply subset_tsupport test
      intro hzero
      apply hpoint
      rw [chart.coordinateTestLift_eq_on_source test hsource, Function.comp_apply, hzero]
    exact ⟨chart.chart point, htest, chart.chart.left_inv hsource⟩
  · exact False.elim (hpoint (indicator_of_notMem hsource _))

theorem coordinateTestLift_tsupport_subset (chart : SmoothCoordinateChart M) (test : SpatialPoint → ℝ)
    (hcompact : HasCompactSupport test) (htarget : tsupport test ⊆ chart.chart.target) :
    tsupport (chart.coordinateTestLift test) ⊆ chart.chart.symm '' tsupport test := by
  apply closure_minimal (chart.coordinateTestLift_support_subset test htarget)
  exact (hcompact.image_of_continuousOn (chart.chart.continuousOn_symm.mono htarget)).isClosed

theorem coordinateTestLift_hasCompactSupport (chart : SmoothCoordinateChart M) (test : SpatialPoint → ℝ)
    (hcompact : HasCompactSupport test) (htarget : tsupport test ⊆ chart.chart.target) :
    HasCompactSupport (chart.coordinateTestLift test) :=
  HasCompactSupport.of_support_subset_isCompact
    (hcompact.image_of_continuousOn (chart.chart.continuousOn_symm.mono htarget))
    (chart.coordinateTestLift_support_subset test htarget)

theorem coordinateTestLift_contMDiff (chart : SmoothCoordinateChart M) (test : SpatialPoint → ℝ)
    (htest : ContDiff ℝ ∞ test) (hcompact : HasCompactSupport test)
    (htarget : tsupport test ⊆ chart.chart.target) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (chart.coordinateTestLift test) := by
  have htestManifold : ContMDiff 𝓘(ℝ, SpatialPoint) 𝓘(ℝ, ℝ) ∞ test := htest.contMDiff
  intro point
  by_cases hsource : point ∈ chart.chart.source
  · exact (htestManifold.contMDiffAt.comp point
      (chart.chart_smooth.contMDiffAt (chart.chart.open_source.mem_nhds hsource))).congr_of_eventuallyEq (chart.coordinateTestLift_eventuallyEq test hsource)
  · have houtside : point ∉ tsupport (chart.coordinateTestLift test) := by
      intro hsupport
      obtain ⟨coordinate, hcoordinate, rfl⟩ :=
        chart.coordinateTestLift_tsupport_subset test hcompact htarget hsupport
      exact hsource (chart.chart.map_target (htarget hcoordinate))
    exact (contMDiffAt_const : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun _ => (0 : ℝ)) point).congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp houtside)

def coordinateTestGenerator (chart : SmoothCoordinateChart M)
    {domain : Set M} (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hcompact : HasCompactSupport test) (htarget : tsupport test ⊆ chart.chart.target)
    (hdomain : chart.chart.symm '' tsupport test ⊆ domain) :
    ManifoldMixedGraph.smoothGenerators domain :=
  ⟨chart.coordinateTestLift test, chart.coordinateTestLift_contMDiff test htest hcompact htarget,
    (chart.coordinateTestLift_tsupport_subset test hcompact htarget).trans hdomain⟩

theorem coordinateTestLift_gradient_pullback (chart : SmoothCoordinateChart M)
    (test : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    gradient (chart.coordinateTestLift test ∘ chart.chart.symm) point = gradient test point := by
  have hlocal : chart.coordinateTestLift test ∘ chart.chart.symm =ᶠ[𝓝 point] test := by
    filter_upwards [chart.chart.open_target.mem_nhds hpoint] with other hother
    exact chart.coordinateTestLift_pullback test hother
  unfold gradient
  rw [hlocal.fderiv_eq]

end

end JSPPenrose.SmoothCoordinateChart
