module

public import JSPPenrose.BoundaryHeight
public import JSPPenrose.SurfaceNormalUniqueness

/-!
The canonical unit normal entering the original manifold from its boundary.
Normalized gradients in overlapping boundary charts agree, which gives
smooth local extensions of one globally defined boundary normal.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem boundaryNormalExtension_eq (data : SmoothInitialData M)
    (first second point : BoundaryPoint M)
    (hfirst : point.val ∈ (chartAt (EuclideanHalfSpace 3) first.val).source)
    (hsecond : point.val ∈ (chartAt (EuclideanHalfSpace 3) second.val).source) :
    data.boundaryNormalExtension first point.val =
      data.boundaryNormalExtension second point.val := by
  apply data.boundarySurface.embedded.unitNormal_eq_of_nonneg_pairing data point
    (data.boundaryNormalExtension_isUnitNormalAt first point hfirst)
    (data.boundaryNormalExtension_isUnitNormalAt second point hsecond)
  change 0 ≤ data.metric.inner point.val
    (data.unitGradient (BoundaryPoint.height first) point.val)
    (data.boundaryNormalExtension second point.val)
  rw [data.unitGradient_pairing]
  apply mul_nonneg (inv_nonneg.mpr (data.tangentNorm_nonneg _ _))
  exact BoundaryPoint.height_derivative_nonneg_of_inward second first point hsecond hfirst
    (data.boundaryNormalExtension second point.val)
    (data.boundaryNormalExtension_height_pos second hsecond).le

def boundaryUnitNormal (data : SmoothInitialData M) :
    data.boundarySurface.embedded.UnitNormalField data where
  value point := data.boundaryNormalExtension point point.val
  isUnitNormal point := data.boundaryNormalExtension_isUnitNormalAt point point
    (_root_.mem_chart_source (EuclideanHalfSpace 3) point.val)
  exists_extension point := by
    refine ⟨data.boundaryNormalExtension point,
      data.boundaryNormalExtension_smoothAt point
        (_root_.mem_chart_source (EuclideanHalfSpace 3) point.val), ?_⟩
    change ∀ᶠ other in 𝓝 point,
      data.boundaryNormalExtension point other.val = data.boundaryNormalExtension other other.val
    filter_upwards [((chartAt (EuclideanHalfSpace 3) point.val).open_source.preimage
      continuous_subtype_val).mem_nhds (_root_.mem_chart_source (EuclideanHalfSpace 3) point.val)]
      with other hother
    exact data.boundaryNormalExtension_eq point other other hother
      (_root_.mem_chart_source (EuclideanHalfSpace 3) other.val)

theorem boundaryUnitNormal_value (data : SmoothInitialData M) (point : BoundaryPoint M) :
    data.boundaryUnitNormal.value point = data.boundaryNormalExtension point point.val := rfl

theorem boundaryUnitNormal_eq_extension (data : SmoothInitialData M)
    (center point : BoundaryPoint M)
    (hpoint : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source) :
    data.boundaryUnitNormal.value point = data.boundaryNormalExtension center point.val :=
  data.boundaryNormalExtension_eq point center point
    (_root_.mem_chart_source (EuclideanHalfSpace 3) point.val) hpoint

theorem boundaryUnitNormal_height_pos (data : SmoothInitialData M)
    (center point : BoundaryPoint M)
    (hpoint : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source) :
    0 < mvfderiv (I := 𝓡∂ 3) (BoundaryPoint.height center) point.val
      (data.boundaryUnitNormal.value point) := by
  rw [data.boundaryUnitNormal_eq_extension center point hpoint]
  exact data.boundaryNormalExtension_height_pos center hpoint

theorem boundaryUnitNormal_unique (data : SmoothInitialData M)
    (center point : BoundaryPoint M)
    (hpoint : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source)
    {normal : SpatialTangent point.val}
    (hnormal : data.boundarySurface.embedded.IsUnitNormalAt data point normal)
    (hinward : 0 ≤ mvfderiv (I := 𝓡∂ 3) (BoundaryPoint.height center) point.val normal) :
    data.boundaryUnitNormal.value point = normal := by
  apply data.boundarySurface.embedded.unitNormal_eq_of_nonneg_pairing data point
    (data.boundaryUnitNormal.isUnitNormal point) hnormal
  rw [data.boundaryUnitNormal_eq_extension center point hpoint]
  change 0 ≤ data.metric.inner point.val
    (data.unitGradient (BoundaryPoint.height center) point.val) normal
  rw [data.unitGradient_pairing]
  exact mul_nonneg (inv_nonneg.mpr (data.tangentNorm_nonneg _ _)) hinward

theorem boundaryNormalExtension_timeReverse (data : SmoothInitialData M)
    (center : BoundaryPoint M) :
    data.timeReverse.boundaryNormalExtension center = data.boundaryNormalExtension center := rfl

theorem boundaryUnitNormal_timeReverse (data : SmoothInitialData M) :
    data.timeReverse.boundaryUnitNormal = data.boundaryUnitNormal.timeReverse := rfl

end

end JSPPenrose.SmoothInitialData
