module

public import JSPPenrose.SurfaceScalarIntegration
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
The coordinate pullback of a smooth compactly supported surface test,
extended by zero, is a genuine smooth compact Euclidean test.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Filter Function Manifold Set
open scoped ContDiff Manifold Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]

def surfaceCoordinateTest (center : S) (test : S → ℝ) : SurfacePoint → ℝ :=
  (extChartAt (𝓡 2) center).target.indicator (test ∘ (extChartAt (𝓡 2) center).symm)

theorem surfaceCoordinateTest_eq_on_target (center : S) (test : S → ℝ)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (extChartAt (𝓡 2) center).target) :
    surfaceCoordinateTest center test coordinate =
      test ((extChartAt (𝓡 2) center).symm coordinate) :=
  indicator_of_mem hcoordinate _

theorem surfaceCoordinateTest_eventuallyEq (center : S) (test : S → ℝ)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (extChartAt (𝓡 2) center).target) :
    surfaceCoordinateTest center test =ᶠ[𝓝 coordinate] test ∘ (extChartAt (𝓡 2) center).symm := by
  filter_upwards [(isOpen_extChartAt_target center).mem_nhds hcoordinate] with other hother
  exact surfaceCoordinateTest_eq_on_target center test hother

theorem surfaceCoordinateTest_chart_apply (center : S) (test : S → ℝ)
    {point : S} (hpoint : point ∈ (extChartAt (𝓡 2) center).source) :
    surfaceCoordinateTest center test ((extChartAt (𝓡 2) center) point) = test point := by
  rw [surfaceCoordinateTest_eq_on_target center test
    ((extChartAt (𝓡 2) center).map_source hpoint), (extChartAt (𝓡 2) center).left_inv hpoint]

theorem surfaceCoordinateTest_comp_chart_eventuallyEq (center : S) (test : S → ℝ)
    {point : S} (hpoint : point ∈ (extChartAt (𝓡 2) center).source) :
    surfaceCoordinateTest center test ∘ (extChartAt (𝓡 2) center) =ᶠ[𝓝 point] test := by
  filter_upwards [(isOpen_extChartAt_source center).mem_nhds hpoint] with other hother
  exact surfaceCoordinateTest_chart_apply center test hother

theorem surfaceCoordinateTest_support_subset (center : S) (test : S → ℝ) :
    support (surfaceCoordinateTest center test) ⊆ (extChartAt (𝓡 2) center) '' tsupport test := by
  intro coordinate hcoordinate
  by_cases htarget : coordinate ∈ (extChartAt (𝓡 2) center).target
  · refine ⟨(extChartAt (𝓡 2) center).symm coordinate, ?_,
      (extChartAt (𝓡 2) center).right_inv htarget⟩
    apply subset_tsupport test
    intro hzero
    apply hcoordinate
    rw [surfaceCoordinateTest_eq_on_target center test htarget]
    exact hzero
  · exact False.elim (hcoordinate (indicator_of_notMem htarget _))

theorem surfaceCoordinateTest_tsupport_subset (center : S) (test : S → ℝ)
    (hcompact : HasCompactSupport test)
    (hsource : tsupport test ⊆ (extChartAt (𝓡 2) center).source) :
    tsupport (surfaceCoordinateTest center test) ⊆ (extChartAt (𝓡 2) center) '' tsupport test := by
  apply closure_minimal (surfaceCoordinateTest_support_subset center test)
  exact (hcompact.image_of_continuousOn ((continuousOn_extChartAt center).mono hsource)).isClosed

theorem surfaceCoordinateTest_tsupport_subset_target (center : S) (test : S → ℝ)
    (hcompact : HasCompactSupport test)
    (hsource : tsupport test ⊆ (extChartAt (𝓡 2) center).source) :
    tsupport (surfaceCoordinateTest center test) ⊆ (extChartAt (𝓡 2) center).target := by
  intro coordinate hcoordinate
  obtain ⟨point, hpoint, rfl⟩ := surfaceCoordinateTest_tsupport_subset center test
    hcompact hsource hcoordinate
  exact (extChartAt (𝓡 2) center).map_source (hsource hpoint)

theorem surfaceCoordinateTest_hasCompactSupport (center : S) (test : S → ℝ)
    (hcompact : HasCompactSupport test)
    (hsource : tsupport test ⊆ (extChartAt (𝓡 2) center).source) :
    HasCompactSupport (surfaceCoordinateTest center test) :=
  HasCompactSupport.of_support_subset_isCompact
    (hcompact.image_of_continuousOn ((continuousOn_extChartAt center).mono hsource))
    (surfaceCoordinateTest_support_subset center test)

theorem surfaceCoordinateTest_contDiff (center : S) (test : S → ℝ)
    (htest : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ test) (hcompact : HasCompactSupport test)
    (hsource : tsupport test ⊆ (extChartAt (𝓡 2) center).source) :
    ContDiff ℝ ∞ (surfaceCoordinateTest center test) := by
  have hcoordinate : ContDiffOn ℝ ∞ (test ∘ (extChartAt (𝓡 2) center).symm)
      (extChartAt (𝓡 2) center).target :=
    (htest.comp_contMDiffOn (contMDiffOn_extChartAt_symm center)).contDiffOn
  apply contDiff_iff_contDiffAt.mpr
  intro coordinate
  by_cases htarget : coordinate ∈ (extChartAt (𝓡 2) center).target
  · exact (hcoordinate.contDiffAt ((isOpen_extChartAt_target center).mem_nhds htarget)).congr_of_eventuallyEq
      (surfaceCoordinateTest_eventuallyEq center test htarget)
  · have houtside : coordinate ∉ tsupport (surfaceCoordinateTest center test) :=
      fun h => htarget (surfaceCoordinateTest_tsupport_subset_target center test hcompact hsource h)
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (0 : SurfacePoint → ℝ) coordinate).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp houtside)

end

end JSPPenrose.EmbeddedSurface
