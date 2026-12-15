module

public import JSPPenrose.SurfaceRestriction
public import JSPPenrose.SurfaceComponents
public import JSPPenrose.SurfaceDefiningFunction

/-!
Nested compact embedded surfaces have the same tangent plane at their common
points. Restricting a unit-normal field preserves its mean curvature, null
expansions, and componentwise marginal or weakly trapped conditions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ClosedSurface

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem tangentPlane_eq_of_subset (first second : ClosedSurface M) (data : SmoothInitialData M)
    (hsubset : second.carrier ⊆ first.carrier) (point : second.carrier) :
    first.embedded.tangentPlane ⟨point.val, hsubset point.property⟩ =
      second.embedded.tangentPlane point := by
  let originalPoint : first.carrier := ⟨point.val, hsubset point.property⟩
  obtain ⟨function, hlocal⟩ := first.embedded.exists_local_definingFunction originalPoint
  have hpoint := hlocal.self_of_nhds
  have hzero : function point.val = 0 := hpoint.2.2.mpr (mem_range_self originalPoint)
  have hlevelFirst : ∀ᶠ other : first.carrier in 𝓝 originalPoint,
      function other.val = function point.val := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually hlocal] with other hother
    exact (hother.2.2.mpr (mem_range_self other)).trans hzero.symm
  have hlevelSecond : ∀ᶠ other : second.carrier in 𝓝 point,
      function other.val = function point.val := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually hlocal] with other hother
    exact (hother.2.2.mpr ⟨⟨other.val, hsubset other.property⟩, rfl⟩).trans hzero.symm
  have hfirst := data.unitGradient_isUnitNormalAt first.embedded originalPoint
    hpoint.1 hpoint.2.1 hlevelFirst
  have hsecond := data.unitGradient_isUnitNormalAt second.embedded point
    hpoint.1 hpoint.2.1 hlevelSecond
  rw [first.embedded.tangentPlane_eq_normalKernel data originalPoint hfirst,
    second.embedded.tangentPlane_eq_normalKernel data point hsecond]
  rfl

theorem isUnitNormalAt_iff_of_subset (first second : ClosedSurface M) (data : SmoothInitialData M)
    (hsubset : second.carrier ⊆ first.carrier) (point : second.carrier)
    (normal : SpatialTangent point.val) :
    second.embedded.IsUnitNormalAt data point normal ↔
      first.embedded.IsUnitNormalAt data ⟨point.val, hsubset point.property⟩ normal := by
  have hplanes := first.tangentPlane_eq_of_subset second data hsubset point
  constructor
  · intro hnormal
    refine ⟨hnormal.1, fun vector => ?_⟩
    have hmember : first.embedded.differential ⟨point.val, hsubset point.property⟩ vector ∈
        first.embedded.tangentPlane ⟨point.val, hsubset point.property⟩ := ⟨vector, rfl⟩
    rw [hplanes] at hmember
    obtain ⟨other, hother⟩ := hmember
    rw [← hother]
    exact hnormal.2 other
  · intro hnormal
    refine ⟨hnormal.1, fun vector => ?_⟩
    have hmember : second.embedded.differential point vector ∈
        second.embedded.tangentPlane point := ⟨vector, rfl⟩
    rw [← hplanes] at hmember
    obtain ⟨other, hother⟩ := hmember
    rw [← hother]
    exact hnormal.2 other

def restrictNormal (first second : ClosedSurface M) (data : SmoothInitialData M)
    (hsubset : second.carrier ⊆ first.carrier)
    (normal : first.embedded.UnitNormalField data) : second.embedded.UnitNormalField data where
  value point := normal.value ⟨point.val, hsubset point.property⟩
  isUnitNormal point := (first.isUnitNormalAt_iff_of_subset second data hsubset point _).mpr
    (normal.isUnitNormal ⟨point.val, hsubset point.property⟩)
  exists_extension point := by
    let inclusion : second.carrier → first.carrier :=
      fun other => ⟨other.val, hsubset other.property⟩
    have hcontinuous : Continuous inclusion := continuous_subtype_val.subtype_mk _
    exact ⟨normal.extension (inclusion point), normal.extension_smooth (inclusion point),
      hcontinuous.continuousAt.eventually (normal.extension_agrees (inclusion point))⟩

theorem restrictNormal_value (first second : ClosedSurface M) (data : SmoothInitialData M)
    (hsubset : second.carrier ⊆ first.carrier)
    (normal : first.embedded.UnitNormalField data) (point : second.carrier) :
    (first.restrictNormal second data hsubset normal).value point =
      normal.value ⟨point.val, hsubset point.property⟩ := rfl

theorem restrictNormal_meanCurvature (first second : ClosedSurface M) (data : SmoothInitialData M)
    (hsubset : second.carrier ⊆ first.carrier)
    (normal : first.embedded.UnitNormalField data) (point : second.carrier) :
    (first.restrictNormal second data hsubset normal).meanCurvature point =
      normal.meanCurvature ⟨point.val, hsubset point.property⟩ := by
  let inclusion : second.carrier → first.carrier :=
    fun other => ⟨other.val, hsubset other.property⟩
  have hcontinuous : Continuous inclusion := continuous_subtype_val.subtype_mk _
  change (first.restrictNormal second data hsubset normal).meanCurvature point =
    second.embedded.meanCurvature data (normal.extension (inclusion point)) point
  apply EmbeddedSurface.UnitNormalField.meanCurvature_eq_of_extension
  · exact (normal.extension_smooth (inclusion point)).mdifferentiableAt (by simp)
  · exact hcontinuous.continuousAt.eventually (normal.extension_agrees (inclusion point))

theorem restrictNormal_nullExpansion (first second : ClosedSurface M) (data : SmoothInitialData M)
    (hsubset : second.carrier ⊆ first.carrier)
    (normal : first.embedded.UnitNormalField data) (sign : HorizonSign) (point : second.carrier) :
    (first.restrictNormal second data hsubset normal).nullExpansion sign point =
      normal.nullExpansion sign ⟨point.val, hsubset point.property⟩ := by
  unfold EmbeddedSurface.UnitNormalField.nullExpansion
  rw [first.restrictNormal_meanCurvature second data hsubset normal point]
  rfl

theorem isComponentwiseMarginal_restrictNormal (first second : ClosedSurface M)
    (data : SmoothInitialData M) (hsubset : second.carrier ⊆ first.carrier)
    (normal : first.embedded.UnitNormalField data)
    (hmarginal : first.IsComponentwiseMarginal data normal) :
    second.IsComponentwiseMarginal data (first.restrictNormal second data hsubset normal) := by
  let inclusion : second.carrier → first.carrier :=
    fun point => ⟨point.val, hsubset point.property⟩
  have hcontinuous : Continuous inclusion := continuous_subtype_val.subtype_mk _
  intro component
  obtain ⟨basePoint, rfl⟩ := ConnectedComponents.surjective_coe component
  obtain ⟨sign, hsign⟩ := hmarginal (ConnectedComponents.mk (inclusion basePoint))
  refine ⟨sign, fun point hpoint => ?_⟩
  rw [first.restrictNormal_nullExpansion second data hsubset normal sign point]
  apply hsign (inclusion point)
  apply ConnectedComponents.coe_eq_coe'.mpr
  exact hcontinuous.mapsTo_connectedComponent basePoint (ConnectedComponents.coe_eq_coe'.mp hpoint)

theorem isComponentwiseWeaklyTrapped_restrictNormal (first second : ClosedSurface M)
    (data : SmoothInitialData M) (hsubset : second.carrier ⊆ first.carrier)
    (normal : first.embedded.UnitNormalField data)
    (htrapped : first.IsComponentwiseWeaklyTrapped data normal) :
    second.IsComponentwiseWeaklyTrapped data (first.restrictNormal second data hsubset normal) := by
  let inclusion : second.carrier → first.carrier :=
    fun point => ⟨point.val, hsubset point.property⟩
  have hcontinuous : Continuous inclusion := continuous_subtype_val.subtype_mk _
  intro component
  obtain ⟨basePoint, rfl⟩ := ConnectedComponents.surjective_coe component
  obtain ⟨sign, hsign⟩ := htrapped (ConnectedComponents.mk (inclusion basePoint))
  refine ⟨sign, fun point hpoint => ?_⟩
  rw [first.restrictNormal_nullExpansion second data hsubset normal sign point]
  apply hsign (inclusion point)
  apply ConnectedComponents.coe_eq_coe'.mpr
  exact hcontinuous.mapsTo_connectedComponent basePoint (ConnectedComponents.coe_eq_coe'.mp hpoint)

end

end JSPPenrose.ClosedSurface
