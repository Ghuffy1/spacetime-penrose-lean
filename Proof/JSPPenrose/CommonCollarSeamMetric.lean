import JSPPenrose.NormalCollarCompactCoordinates
import JSPPenrose.OutwardCollarCoordinateMetric

/-!
The original normal-collar pullback and the outward-oriented constructed
collar have the same complete metric matrix on their common initial leaf.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [Fact (left < right)]

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem compactMap_coordinateVector
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (center : S) (point : S × Icc left right)
    (hpoint : point.1 ∈ (chartAt SurfacePoint center).source)
    (hleft : left < point.2.val) (hright : point.2.val < right) (index : SpatialIndex) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactMap collar) point
        ((ProductCollar.interiorChart center).coordinateVector index point) =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) collar (timeFirstInclusion point)
        (Prod.swap (ProductCollar.coordinateFrame center (ProductCollar.rechartedInclusion point) index)) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
    ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  let swap := Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) S ℝ ∞
  have hcollar : collar.MDifferentiable (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) :=
    ⟨hforward.mdifferentiableOn (by simp), hbackward.mdifferentiableOn (by simp)⟩
  change mfderiv (𝓡∂ 3) (𝓡∂ 3) (collar ∘ (swap ∘ ProductCollar.rechartedInclusion)) point
    ((ProductCollar.interiorChart center).coordinateVector index point) = _
  erw [mfderiv_comp point (hcollar.mdifferentiableAt (hcontained point))
    (timeFirstInclusion_smooth.contMDiffAt.mdifferentiableAt (by simp)),
    mfderiv_comp point (swap.contMDiffAt.mdifferentiableAt (by simp))
      (ProductCollar.rechartedInclusion_smooth.contMDiffAt.mdifferentiableAt (by simp))]
  change mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) collar (timeFirstInclusion point)
    (mfderiv ProductCollar.model (𝓘(ℝ, ℝ).prod (𝓡 2)) swap (ProductCollar.rechartedInclusion point)
      (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion point
        ((ProductCollar.interiorChart center).coordinateVector index point))) = _
  rw [ProductCollar.inclusion_coordinateVector center point hpoint hleft hright]
  have hswap : mfderiv ProductCollar.model (𝓘(ℝ, ℝ).prod (𝓡 2)) swap
      (ProductCollar.rechartedInclusion point) =
        ContinuousLinearMap.prod (ContinuousLinearMap.snd ℝ (SurfaceTangent point.1) ℝ)
          (ContinuousLinearMap.fst ℝ (SurfaceTangent point.1) ℝ) := by
    change mfderiv ProductCollar.model (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun pair : S × ℝ => (pair.2, pair.1)) (ProductCollar.rechartedInclusion point) = _
    rw [mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst, mfderiv_snd, mfderiv_fst]
    rfl
  rw [hswap]
  rfl

omit [T2Space M] in
theorem compact_metric_zero [CompactSpace S]
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data)
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (hzero : ∀ point, collar (0, point) = surface.map point)
    (hvelocity : ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => collar (parameter, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normal.value point)))
    (hleft : left < 0) (hright : 0 < right) (center : S) (coordinate : SurfacePoint)
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    (ProductCollar.interiorChart center).metricInCoordinates
      (compactInitialData data collar hforward hbackward hcontained)
      (CollarCoordinates.leafInclusion 0 coordinate) =
        CollarCoordinates.blockTensor 1 0 (surface.surfaceChartMetric data center coordinate) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
    ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  let point : S × Icc left right := ((chartAt SurfacePoint center).symm coordinate,
    ⟨0, hleft.le, hright.le⟩)
  let chart := ProductCollar.interiorChart (left := left) (right := right) center
  have htarget : CollarCoordinates.leafInclusion 0 coordinate ∈ chart.chart.target := by
    rw [ProductCollar.interiorChart_target]
    rw [mem_ofPred, CollarCoordinates.leafInclusion_zero]
    simpa only [CollarCoordinates.leafInclusion, zero_smul, add_zero,
      BoundaryModel.projection_inclusion] using And.intro hcoordinate (And.intro hleft hright)
  have hpoint : chart.chart.symm (CollarCoordinates.leafInclusion 0 coordinate) = point := by
    have hvalue := ProductCollar.inclusion_inverseChart_value (S := S)
      (coordinate := CollarCoordinates.leafInclusion 0 coordinate) center
      (by simpa only [CollarCoordinates.leafInclusion_zero] using hleft)
      (by simpa only [CollarCoordinates.leafInclusion_zero] using hright)
    apply Prod.ext
    · have e := congrArg Prod.fst hvalue
      change _ = (chartAt SurfacePoint center).symm
        (BoundaryModel.projection (CollarCoordinates.leafInclusion 0 coordinate)) at e
      simpa only [point, CollarCoordinates.leafInclusion, zero_smul, add_zero,
        BoundaryModel.projection_inclusion] using! e
    · apply Subtype.ext
      have e := congrArg Prod.snd hvalue
      change _ = (CollarCoordinates.leafInclusion 0 coordinate) 0 at e
      rw [CollarCoordinates.leafInclusion_zero] at e
      exact e
  have hmap (index : SpatialIndex) :
      mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactMap collar) point
          (chart.inverseDifferential (CollarCoordinates.leafInclusion 0 coordinate) (spatialDirection index)) =
        Fin.cases (normal.value point.1)
          (fun index => surface.differential point.1
            (EmbeddedSurface.surfaceCoordinateVector center index point.1)) index := by
    have hvector := compactMap_coordinateVector collar hforward hbackward hcontained center point
      ((chartAt SurfacePoint center).map_target hcoordinate) hleft hright index
    have hcoordinateVector : chart.coordinateVector index point =
        chart.inverseDifferential (CollarCoordinates.leafInclusion 0 coordinate)
          (spatialDirection index) := by
      rw [← hpoint]
      exact chart.coordinateVector_in_chart index htarget
    rw [hcoordinateVector] at hvector
    erw [differential_zero normal collar hforward hzero hvelocity point.1 (hcontained point)] at hvector
    rw [hvector]
    refine Fin.cases ?_ (fun index => ?_) index
    · simp [ProductCollar.coordinateFrame, ProductCollar.timeField]
    · simp [ProductCollar.coordinateFrame, ProductCollar.leafLift]
      rfl
  ext row column
  change data.metric.inner (compactMap collar (chart.chart.symm (CollarCoordinates.leafInclusion 0 coordinate)))
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactMap collar)
      (chart.chart.symm (CollarCoordinates.leafInclusion 0 coordinate))
      (chart.inverseDifferential (CollarCoordinates.leafInclusion 0 coordinate) (spatialDirection row)))
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactMap collar)
      (chart.chart.symm (CollarCoordinates.leafInclusion 0 coordinate))
      (chart.inverseDifferential (CollarCoordinates.leafInclusion 0 coordinate) (spatialDirection column))) = _
  rw [hpoint]
  erw [hmap row, hmap column]
  change data.metric.inner (collar (0, point.1)) _ _ = _
  rw [hzero]
  refine Fin.cases ?_ (fun row => ?_) row
  · refine Fin.cases ?_ (fun column => ?_) column
    · exact (normal.isUnitNormal point.1).1
    · exact (normal.isUnitNormal point.1).2 _
  · refine Fin.cases ?_ (fun column => ?_) column
    · rw [data.metric.symm]
      exact (normal.isUnitNormal point.1).2 _
    · exact (surface.surfaceChartMetric_apply data center hcoordinate row column).symm

end

end JSPPenrose.NormalCollarData
