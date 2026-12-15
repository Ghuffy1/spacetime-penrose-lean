module

public import JSPPenrose.IntrinsicScalarEnergy
public import JSPPenrose.AnalyticPatchCoordinates
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
Compactly supported Euclidean tests in a sheared boundary ball lift to
smooth manifold tests. Their support may meet the physical boundary.
The support bound uses the compact upper part of the Euclidean test
support, which remains inside the relatively open patch domain.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryScalarPatch

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M}

theorem parametrization_mem_domain_of_mem_open_ball
    (patch : BoundaryScalarPatch data) {point : SpatialPoint}
    (hball : point ∈ ball patch.base patch.radius) (hrange : point ∈ range (𝓡∂ 3)) :
    patch.coordinates.parametrization point ∈ patch.coordinates.domain := by
  have hsource : point ∈ patch.change.source := patch.closedBall_subset_source
    (closedBall_subset_closedBall patch.radius_le_outerRadius (ball_subset_closedBall hball))
  have htarget : patch.change point ∈ (extChartAt (𝓡∂ 3) patch.center.val).target :=
    patch.maps_halfSpace ⟨hsource, hrange⟩
  have hparam : patch.coordinates.parametrization point =
      (extChartAt (𝓡∂ 3) patch.center.val).symm (patch.change point) := by
    change (extChartAt (𝓡∂ 3) patch.center.val).symm
      (BoundaryShear.shearMap 0 patch.coefficient point) = _
    rw [BoundaryScalarPatch.coefficient, ← patch.formula]
  rw [hparam]
  change (extChartAt (𝓡∂ 3) patch.center.val).symm (patch.change point) ∈
    (extChartAt (𝓡∂ 3) patch.center.val).source ∩
      (extChartAt (𝓡∂ 3) patch.center.val) ⁻¹'
        (patch.change.target ∩ patch.change.symm ⁻¹' ball patch.base patch.radius)
  refine ⟨(extChartAt (𝓡∂ 3) patch.center.val).map_target htarget, ?_⟩
  change (extChartAt (𝓡∂ 3) patch.center.val)
    ((extChartAt (𝓡∂ 3) patch.center.val).symm (patch.change point)) ∈
      patch.change.target ∩ patch.change.symm ⁻¹' ball patch.base patch.radius
  rw [(extChartAt (𝓡∂ 3) patch.center.val).right_inv htarget]
  refine ⟨patch.change.map_source hsource, ?_⟩
  change patch.change.symm (patch.change point) ∈ ball patch.base patch.radius
  rwa [patch.change.left_inv hsource]

def boundaryTestLift (patch : BoundaryScalarPatch data) (test : SpatialPoint → ℝ) : M → ℝ :=
  patch.coordinates.domain.indicator (test ∘ patch.coordinates.coordinate)

theorem boundaryTestLift_eq_on_domain (patch : BoundaryScalarPatch data)
    (test : SpatialPoint → ℝ) :
    EqOn (patch.boundaryTestLift test) (test ∘ patch.coordinates.coordinate) patch.coordinates.domain := by
  intro point hpoint
  exact indicator_of_mem hpoint _

theorem boundaryTestLift_support_subset (patch : BoundaryScalarPatch data)
    (test : SpatialPoint → ℝ) :
    Function.support (patch.boundaryTestLift test) ⊆
      patch.coordinates.parametrization '' (tsupport test ∩ range (𝓡∂ 3)) := by
  intro point hpoint
  by_cases hdomain : point ∈ patch.coordinates.domain
  · have htest : patch.coordinates.coordinate point ∈ tsupport test := by
      apply subset_tsupport test
      intro hzero
      apply hpoint
      rw [patch.boundaryTestLift_eq_on_domain test hdomain, Function.comp_apply, hzero]
    exact ⟨patch.coordinates.coordinate point,
      ⟨htest, (patch.coordinates.coordinate_mapsTo hdomain).2⟩,
      patch.coordinates.parametrization_coordinate point hdomain⟩
  · exact False.elim (hpoint (indicator_of_notMem hdomain _))

theorem boundaryTestLift_tsupport_subset (patch : BoundaryScalarPatch data)
    (test : SpatialPoint → ℝ) (hcompact : HasCompactSupport test)
    (hsupport : tsupport test ⊆ ball patch.base patch.radius) :
    tsupport (patch.boundaryTestLift test) ⊆
      patch.coordinates.parametrization '' (tsupport test ∩ range (𝓡∂ 3)) := by
  have htarget : tsupport test ∩ range (𝓡∂ 3) ⊆ patch.coordinates.target := by
    intro point hpoint
    exact ⟨ball_subset_closedBall (hsupport hpoint.1), hpoint.2⟩
  have hcompactUpper : IsCompact (tsupport test ∩ range (𝓡∂ 3)) :=
    hcompact.inter_right (𝓡∂ 3).isClosed_range
  apply closure_minimal (patch.boundaryTestLift_support_subset test)
  exact (hcompactUpper.image_of_continuousOn
    (patch.coordinates.parametrization_smooth.continuousOn.mono htarget)).isClosed

theorem boundaryTestLift_hasCompactSupport (patch : BoundaryScalarPatch data)
    (test : SpatialPoint → ℝ) (hcompact : HasCompactSupport test)
    (hsupport : tsupport test ⊆ ball patch.base patch.radius) :
    HasCompactSupport (patch.boundaryTestLift test) := by
  have htarget : tsupport test ∩ range (𝓡∂ 3) ⊆ patch.coordinates.target := by
    intro point hpoint
    exact ⟨ball_subset_closedBall (hsupport hpoint.1), hpoint.2⟩
  exact HasCompactSupport.of_support_subset_isCompact
    ((hcompact.inter_right (𝓡∂ 3).isClosed_range).image_of_continuousOn
      (patch.coordinates.parametrization_smooth.continuousOn.mono htarget))
    (patch.boundaryTestLift_support_subset test)

theorem boundaryTestLift_contMDiff (patch : BoundaryScalarPatch data)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hcompact : HasCompactSupport test)
    (hsupport : tsupport test ⊆ ball patch.base patch.radius) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (patch.boundaryTestLift test) := by
  have htestManifold : ContMDiff 𝓘(ℝ, SpatialPoint) 𝓘(ℝ, ℝ) ∞ test := htest.contMDiff
  intro point
  by_cases hdomain : point ∈ patch.coordinates.domain
  · have hlocal : patch.boundaryTestLift test =ᶠ[𝓝 point]
        test ∘ patch.coordinates.coordinate := by
      filter_upwards [patch.coordinates.domain_open.mem_nhds hdomain] with other hother
      exact patch.boundaryTestLift_eq_on_domain test hother
    exact (htestManifold.contMDiffAt.comp point
      (patch.coordinates.coordinate_smooth.contMDiffAt
        (patch.coordinates.domain_open.mem_nhds hdomain))).congr_of_eventuallyEq hlocal
  · have houtside : point ∉ tsupport (patch.boundaryTestLift test) := by
      intro hpoint
      obtain ⟨coordinate, hcoordinate, rfl⟩ :=
        patch.boundaryTestLift_tsupport_subset test hcompact hsupport hpoint
      exact hdomain (patch.parametrization_mem_domain_of_mem_open_ball
        (hsupport hcoordinate.1) hcoordinate.2)
    exact (contMDiffAt_const : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun _ => (0 : ℝ)) point).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp houtside)

theorem boundaryTestLift_pullback (patch : BoundaryScalarPatch data)
    (test : SpatialPoint → ℝ) {point : SpatialPoint}
    (hball : point ∈ ball patch.base patch.radius) (hrange : point ∈ range (𝓡∂ 3)) :
    patch.boundaryTestLift test (patch.coordinates.parametrization point) = test point := by
  rw [patch.boundaryTestLift_eq_on_domain test
    (patch.parametrization_mem_domain_of_mem_open_ball hball hrange), Function.comp_apply,
    patch.coordinates.coordinate_parametrization point ⟨ball_subset_closedBall hball, hrange⟩]

def boundaryTestGenerator (patch : BoundaryScalarPatch data)
    {domain : Set M} (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hcompact : HasCompactSupport test)
    (hsupport : tsupport test ⊆ ball patch.base patch.radius)
    (hdomain : patch.coordinates.parametrization '' (tsupport test ∩ range (𝓡∂ 3)) ⊆ domain) :
    ManifoldMixedGraph.smoothGenerators domain :=
  ⟨patch.boundaryTestLift test, patch.boundaryTestLift_contMDiff test htest hcompact hsupport,
    (patch.boundaryTestLift_tsupport_subset test hcompact hsupport).trans hdomain⟩

end

end JSPPenrose.BoundaryScalarPatch
