module

public import JSPPenrose.CoordinateFrame
public import Mathlib.Topology.Algebra.Support

/-!
An ambient smooth vector field with compact support in a smooth chart
has a globally smooth Euclidean coordinate representative, extended by
zero away from the chart target. Its support stays compactly inside the
target, and the inverse differential recovers the original vector.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

def coordinateVectorExtension (chart : SmoothCoordinateChart M)
    (field : SpatialVectorField M) : SpatialPoint → SpatialPoint :=
  chart.chart.target.indicator (fun coordinate =>
    mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart (chart.chart.symm coordinate)
      (field (chart.chart.symm coordinate)))

theorem coordinateVectorExtension_support (chart : SmoothCoordinateChart M)
    (field : SpatialVectorField M)
    (hcompact : IsCompact (closure {point : M | field point ≠ 0}))
    (hsource : closure {point : M | field point ≠ 0} ⊆ chart.chart.source) :
    tsupport (chart.coordinateVectorExtension field) ⊆
      chart.chart '' closure {point : M | field point ≠ 0} := by
  classical
  have himageCompact : IsCompact (chart.chart '' closure {point : M | field point ≠ 0}) :=
    hcompact.image_of_continuousOn (chart.chart.continuousOn.mono hsource)
  apply closure_minimal _ himageCompact.isClosed
  intro coordinate hcoordinate
  by_cases htarget : coordinate ∈ chart.chart.target
  · refine ⟨chart.chart.symm coordinate, ?_, chart.chart.right_inv htarget⟩
    apply subset_closure
    intro hzero
    apply hcoordinate
    simp only [coordinateVectorExtension, indicator_of_mem htarget, hzero, map_zero]
  · exact False.elim (hcoordinate (by simp only [coordinateVectorExtension, indicator_of_notMem htarget]))

theorem coordinateVectorExtension_contDiff (chart : SmoothCoordinateChart M)
    (field : SpatialVectorField M)
    (hsmooth : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun point => TotalSpace.mk' SpatialPoint point (field point)))
    (hcompact : IsCompact (closure {point : M | field point ≠ 0}))
    (hsource : closure {point : M | field point ≠ 0} ⊆ chart.chart.source) :
    ContDiff ℝ ∞ (chart.coordinateVectorExtension field) := by
  apply contDiff_iff_contDiffAt.mpr
  intro coordinate
  by_cases hcoordinate : coordinate ∈ tsupport (chart.coordinateVectorExtension field)
  ·
    obtain ⟨point, hpoint, rfl⟩ := chart.coordinateVectorExtension_support field hcompact hsource hcoordinate
    have hpointSource := hsource hpoint
    have htarget := chart.chart.map_source hpointSource
    have hfieldAt := hsmooth point
    have hderivative := (chart.chart_smooth.contMDiffAt
      (chart.chart.open_source.mem_nhds hpointSource)).contMDiffAt_tangentMap
      (X := TotalSpace.mk' SpatialPoint point (field point)) (m := ∞) (by simp)
    have hpush := hderivative.comp point hfieldAt
    have hvalue : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞
        (fun other => mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart other (field other)) point :=
      (contMDiff_snd_tangentBundle_modelSpace SpatialPoint 𝓘(ℝ, SpatialPoint)).contMDiffAt.comp point hpush
    have hback := chart.chart.left_inv hpointSource
    have hinverse := chart.inverse_smooth.contMDiffAt (chart.chart.open_target.mem_nhds htarget)
    have hvalueAt : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞
        (fun other => mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart other (field other))
        (chart.chart.symm (chart.chart point)) := by
      rwa [hback]
    have hcomposition := hvalueAt.comp (chart.chart point) hinverse
    apply hcomposition.contDiffAt.congr_of_eventuallyEq
    filter_upwards [chart.chart.open_target.mem_nhds htarget] with other hother
    simp only [coordinateVectorExtension, indicator_of_mem hother, Function.comp_apply]
  · exact (contDiffAt_const (c := (0 : SpatialPoint))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hcoordinate)


theorem coordinateVectorExtension_hasCompactSupport (chart : SmoothCoordinateChart M)
    (field : SpatialVectorField M)
    (hcompact : IsCompact (closure {point : M | field point ≠ 0}))
    (hsource : closure {point : M | field point ≠ 0} ⊆ chart.chart.source) :
    HasCompactSupport (chart.coordinateVectorExtension field) :=
  (hcompact.image_of_continuousOn (chart.chart.continuousOn.mono hsource)).of_isClosed_subset
    (isClosed_tsupport _) (chart.coordinateVectorExtension_support field hcompact hsource)

theorem coordinateVectorExtension_inverse (chart : SmoothCoordinateChart M)
    (field : SpatialVectorField M) {point : M} (hpoint : point ∈ chart.chart.source) :
    chart.inverseDifferential (chart.chart point)
      (chart.coordinateVectorExtension field (chart.chart point)) = field point := by
  rw [coordinateVectorExtension, indicator_of_mem (chart.chart.map_source hpoint), chart.chart.left_inv hpoint]
  have h := congrArg (fun derivative => derivative (field point))
    (chart.chart_differentiable.symm_comp_deriv hpoint)
  exact h

end

end JSPPenrose.SmoothCoordinateChart
