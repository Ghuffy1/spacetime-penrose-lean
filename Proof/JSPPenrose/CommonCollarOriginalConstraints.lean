import JSPPenrose.NormalCollarCompactCoordinates
import JSPPenrose.LocalConstraintDensities

/-!
The actual original constraints pull back through the normal collar.
Equality of the coordinate metric and tensor germs gives both scalar
energy and squared momentum norm without an assumed naturality formula.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] {left right : ℝ} [Fact (left < right)]

omit [T2Space M] in
theorem compact_original_constraint_densities
    (data : SmoothInitialData M) (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (point : S × Icc left right) (hleft : left < point.2.val) (hright : point.2.val < right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    let actual := compactInitialData data collar hforward hbackward hcontained
    actual.intrinsicEnergyDensity point = data.intrinsicEnergyDensity (compactMap collar point) ∧
      actual.intrinsicMomentumNormSq point = data.intrinsicMomentumNormSq (compactMap collar point) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  let actual := compactInitialData data collar hforward hbackward hcontained
  let chart := ProductCollar.interiorChart (left := left) (right := right) point.1
  let ambient := NormalCollarChart.chart collar hforward hbackward point.1
  let coordinate := chart.chart point
  have hsource : point ∈ chart.chart.source := by
    rw [ProductCollar.interiorChart_source]
    exact ⟨mem_chart_source SurfacePoint point.1, hleft, hright⟩
  have htarget : coordinate ∈ chart.chart.target := chart.chart.map_source hsource
  have htargetParts := htarget
  rw [ProductCollar.interiorChart_target] at htargetParts
  have hgerms := compact_coordinate_germs data collar hforward hbackward hcontained point.1 coordinate
    htargetParts.1 htargetParts.2.1 htargetParts.2.2
  have hambientSource : compactMap collar point ∈ ambient.chart.source := by
    change collar (timeFirstInclusion point) ∈
      (collar.symm.trans (NormalCollarChart.productChart point.1)).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨collar.map_source (hcontained point), ?_⟩
    rw [mem_preimage, collar.left_inv (hcontained point), NormalCollarChart.productChart_source]
    exact ⟨mem_univ _, mem_chart_source SurfacePoint point.1⟩
  have hambientValue : ambient.chart (compactMap collar point) = coordinate := by
    change NormalCollarChart.productChart point.1 (collar.symm (collar (timeFirstInclusion point))) = _
    rw [collar.left_inv (hcontained point)]
    rfl
  have hambientTarget : coordinate ∈ ambient.chart.target := by
    rw [← hambientValue]
    exact ambient.chart.map_source hambientSource
  have hinverse : ambient.chart.symm coordinate = compactMap collar point := by
    rw [← hambientValue, ambient.chart.left_inv hambientSource]
  have hfirst := chart.constraint_densities_of_germs actual htarget hgerms.1 hgerms.2
  have hsecond := ambient.constraint_densities_of_germs data hambientTarget
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
  rw [chart.chart.left_inv hsource] at hfirst
  rw [hinverse] at hsecond
  exact ⟨hfirst.2.1.trans hsecond.2.1.symm, hfirst.2.2.2.1.trans hsecond.2.2.2.1.symm⟩

omit [T2Space M] in
theorem compact_original_strict_at_zero
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (hzero : ∀ point, collar (0, point) = surface.map point)
    (hleft : left < 0) (hright : 0 < right)
    (supply : ℝ) (hstrict : ∀ point, supply ≤ data.intrinsicEnergyDensity (surface.map point) -
        Real.sqrt (data.intrinsicMomentumNormSq (surface.map point))) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    let actual := compactInitialData data collar hforward hbackward hcontained
    ∀ point, supply ≤ actual.intrinsicEnergyDensity (point, ⟨0, hleft.le, hright.le⟩) -
        Real.sqrt (actual.intrinsicMomentumNormSq (point, ⟨0, hleft.le, hright.le⟩)) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  dsimp only
  intro point
  have h := compact_original_constraint_densities data collar hforward hbackward hcontained
    (point, ⟨0, hleft.le, hright.le⟩) hleft hright
  rw [h.1, h.2]
  change supply ≤ data.intrinsicEnergyDensity (collar (0, point)) -
        Real.sqrt (data.intrinsicMomentumNormSq (collar (0, point)))
  rw [hzero]
  exact hstrict point

end

end JSPPenrose.NormalCollarData
