module

public import JSPPenrose.SurfaceRestriction
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
The inclusion of an open surface subset has the identity derivative in
the common model tangent space. This gives exact derivative equality
for restrictions and is the first step in comparing induced operators
on a connected component with their full-surface expressions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace Topology
open scoped ContDiff Manifold Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem surface_open_subtype_mfderiv (domain : Opens S) (point : domain) :
    mfderiv (𝓡 2) (𝓡 2) (Subtype.val : domain → S) point =
      (ContinuousLinearMap.id ℝ SurfacePoint : SurfacePoint →L[ℝ] SurfacePoint) := by
  have hsmooth : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : domain → S) := contMDiff_subtype_val
  rw [(hsmooth.mdifferentiableAt (by simp)).mfderiv_abuse]
  have hchart := domain.chartAt_subtype_val_symm_eventuallyEq (H := SurfacePoint) (x := point)
  have hwritten : writtenInExtChartAt (𝓡 2) (𝓡 2) point (Subtype.val : domain → S)
      =ᶠ[𝓝 ((extChartAt (𝓡 2) point) point)] (id : SurfacePoint → SurfacePoint) := by
    have htarget : (chartAt SurfacePoint point.val).target ∈
        𝓝 (chartAt SurfacePoint point.val point.val) :=
      (chartAt SurfacePoint point.val).open_target.mem_nhds
        ((chartAt SurfacePoint point.val).map_source (mem_chart_source SurfacePoint point.val))
    change writtenInExtChartAt (𝓡 2) (𝓡 2) point (Subtype.val : domain → S)
      =ᶠ[𝓝 (chartAt SurfacePoint point.val point.val)] id
    filter_upwards [hchart, htarget] with coordinate hequal hcoordinate
    change (chartAt SurfacePoint point.val)
      (Subtype.val ((chartAt SurfacePoint point).symm coordinate)) = coordinate
    simp only [Function.comp_apply] at hequal
    rw [← hequal]
    exact (chartAt SurfacePoint point.val).right_inv hcoordinate
  have hderivative : fderiv ℝ (writtenInExtChartAt (𝓡 2) (𝓡 2) point (Subtype.val : domain → S))
      ((extChartAt (𝓡 2) point) point) = ContinuousLinearMap.id ℝ SurfacePoint := by
    rw [hwritten.fderiv_eq, fderiv_id]
  simpa only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ] using hderivative

theorem surface_open_subtype_restriction_derivative (domain : Opens S) (function : S → ℝ)
    (point : domain) (hfunction : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) function point.val) :
    mvfderiv (I := 𝓡 2) (fun other : domain => function other.val) point =
      mvfderiv (I := 𝓡 2) function point.val := by
  have hinclusion := (contMDiff_subtype_val (I := 𝓡 2) (U := domain) (n := ∞)).mdifferentiableAt
    (x := point) (by simp)
  change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (function ∘ Subtype.val) point = _
  rw [mfderiv_comp point hfunction hinclusion, surface_open_subtype_mfderiv]
  exact ContinuousLinearMap.comp_id _

end

end JSPPenrose
