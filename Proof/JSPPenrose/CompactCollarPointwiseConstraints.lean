import JSPPenrose.CompactCollarConstraintIdentities

/-!
The intrinsic collar constraints at an arbitrary interior product point.
The result no longer depends on a selected surface chart.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [Fact (left < right)]

local instance compactCollarPointwiseConstraintsInstance0 : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
local instance compactCollarPointwiseConstraintsInstance1 : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold

theorem compact_pointwise_constraint_identities [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient : S × ℝ → ℝ) (normalCorrection amplitude : ℝ → ℝ)
    (field : SurfaceVectorField S)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hnormal : ContDiff ℝ ∞ normalCorrection) (hamplitude : ContDiff ℝ ∞ amplitude)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hpositive : ∀ point, 0 < lapse point)
    (hevolution : ∀ point : S × ℝ,
      deriv (fun time => factor (point.1, time)) point.2 = -lapse point * coefficient point)
    (point : S × Set.Icc left right) (hleft : left < point.2.val) (hright : point.2.val < right) :
    let fullField := fun point : S × ℝ => amplitude point.2 • field point.1
    let hfullField := separatedField_joint_smooth amplitude field hamplitude hfield
    let hnormalField := hnormal.comp_contMDiff (contMDiff_snd :
      ContMDiff model 𝓘(ℝ, ℝ) ∞ (@Prod.snd S ℝ))
    let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient
      (fun point => normalCorrection point.2) fullField hlapse hfactor hcoefficient hnormalField hfullField
      (fun point => (hpositive point).ne')
    let nativePoint := (point.1, point.2.val)
    let normalValue := normalConstraintExpression surface data lapse factor coefficient normalCorrection fullField nativePoint
    let nullValue := nullConstraintExpression surface data lapse factor fullField nativePoint
    let tangentVector := tangentialConstraintVector surface data lapse coefficient field amplitude nativePoint
    actual.intrinsicEnergyDensity point = nullValue - normalValue ∧
      actual.intrinsicMomentumNormSq point = normalValue ^ 2 + Real.exp (-(2 * factor nativePoint)) *
        surface.inducedMetric data point.1 tangentVector tangentVector := by
  let fullField := fun point : S × ℝ => amplitude point.2 • field point.1
  have hfullField : ContMDiff model (𝓡 2).tangent ∞
      (fun point : S × ℝ => TotalSpace.mk' SurfacePoint point.1 (fullField point)) :=
    separatedField_joint_smooth amplitude field hamplitude hfield
  have hnormalField : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun point : S × ℝ => normalCorrection point.2) :=
    hnormal.comp_contMDiff contMDiff_snd
  let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient
    (fun point => normalCorrection point.2) fullField hlapse hfactor hcoefficient hnormalField hfullField
    (fun point => (hpositive point).ne')
  let chart := interiorChart (left := left) (right := right) point.1
  let coordinate := chart.chart point
  have hsource : point ∈ chart.chart.source := by
    change point ∈ (interiorChart (left := left) (right := right) point.1).chart.source
    rw [interiorChart_source]
    exact ⟨mem_chart_source SurfacePoint point.1, hleft, hright⟩
  have hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint point.1).target := by
    change (chartAt SurfacePoint point.1) point.1 ∈ (chartAt SurfacePoint point.1).target
    exact (chartAt SurfacePoint point.1).map_source (mem_chart_source SurfacePoint point.1)
  have htime : coordinate 0 = point.2.val := rfl
  have hnative : coordinatePoint point.1 coordinate = (point.1, point.2.val) := by
    apply Prod.ext
    · change (chartAt SurfacePoint point.1).symm ((chartAt SurfacePoint point.1) point.1) = point.1
      exact (chartAt SurfacePoint point.1).left_inv (mem_chart_source SurfacePoint point.1)
    · rfl
  have hidentities := compact_intrinsic_constraint_identities surface data lapse factor coefficient
    normalCorrection amplitude field hlapse hfactor hcoefficient hnormal hamplitude hfield hpositive hevolution
    point.1 hcoordinate (by simpa only [htime] using hleft) (by simpa only [htime] using hright)
  have henergy : actual.intrinsicEnergyDensity (chart.chart.symm coordinate) =
      nullConstraintExpression surface data lapse factor fullField (coordinatePoint point.1 coordinate) -
        normalConstraintExpression surface data lapse factor coefficient normalCorrection fullField
          (coordinatePoint point.1 coordinate) := hidentities.1
  have hnorm : actual.intrinsicMomentumNormSq (chart.chart.symm coordinate) =
      (normalConstraintExpression surface data lapse factor coefficient normalCorrection fullField
        (coordinatePoint point.1 coordinate)) ^ 2 +
      Real.exp (-(2 * factor (coordinatePoint point.1 coordinate))) *
        surface.inducedMetric data (coordinatePoint point.1 coordinate).1
          (tangentialConstraintVector surface data lapse coefficient field amplitude (coordinatePoint point.1 coordinate))
          (tangentialConstraintVector surface data lapse coefficient field amplitude (coordinatePoint point.1 coordinate)) :=
    hidentities.2.2
  rw [chart.chart.left_inv hsource, hnative] at henergy hnorm
  exact ⟨henergy, hnorm⟩

end

end JSPPenrose.ProductCollar
