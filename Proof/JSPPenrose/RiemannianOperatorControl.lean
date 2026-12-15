module

public import JSPPenrose.BoundaryPushRegularity
public import JSPPenrose.NormalizedChart

/-!
Control of a tangent-space operator by its fixed-chart representative and
the metric distortion of the source and target trivializations.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.RiemannianVolume

noncomputable section

open Bundle FiberBundle Filter Manifold Set Topology
open scoped Topology ContDiff Manifold

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
  [RiemannianBundle (SpatialTangent : M → Type _)]

theorem norm_le_trivialization_factors (base source target : M)
    (operator : SpatialTangent source →L[ℝ] SpatialTangent target)
    (hsource : source ∈ (trivializationAt SpatialPoint (SpatialTangent : M → Type _) base).baseSet)
    (htarget : target ∈ (trivializationAt SpatialPoint (SpatialTangent : M → Type _) base).baseSet) :
    let chart := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
    let coordinates := ContinuousLinearMap.inCoordinates SpatialPoint (SpatialTangent : M → Type _)
      SpatialPoint (SpatialTangent : M → Type _) base source base target operator
    ‖operator‖ ≤
      (‖chart.symmL ℝ target ∘L chart.continuousLinearMapAt ℝ base‖ *
        ‖chart.symmL ℝ base ∘L coordinates ∘L chart.continuousLinearMapAt ℝ base‖) *
        ‖chart.symmL ℝ base ∘L chart.continuousLinearMapAt ℝ source‖ := by
  let chart := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
  let coordinates := ContinuousLinearMap.inCoordinates SpatialPoint (SpatialTangent : M → Type _)
    SpatialPoint (SpatialTangent : M → Type _) base source base target operator
  let left := chart.symmL ℝ target ∘L chart.continuousLinearMapAt ℝ base
  let middle := chart.symmL ℝ base ∘L coordinates ∘L chart.continuousLinearMapAt ℝ base
  let right := chart.symmL ℝ base ∘L chart.continuousLinearMapAt ℝ source
  have hbase : base ∈ chart.baseSet := mem_baseSet_trivializationAt' base
  have hfactor : (left ∘L middle) ∘L right = operator := by
    apply ContinuousLinearMap.ext
    intro vector
    simp only [left, middle, right, coordinates, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply]
    dsimp only [chart] at *
    simp only [Trivialization.continuousLinearMapAt_symmL _ hbase,
      Trivialization.symmL_continuousLinearMapAt _ hsource,
      Trivialization.symmL_continuousLinearMapAt _ htarget]
  change ‖operator‖ ≤ (‖left‖ * ‖middle‖) * ‖right‖
  calc
    ‖operator‖ = ‖(left ∘L middle) ∘L right‖ := congrArg norm hfactor.symm
    _ ≤ ‖left ∘L middle‖ * ‖right‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖left‖ * ‖middle‖) * ‖right‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le _ _

end

end JSPPenrose.RiemannianVolume
