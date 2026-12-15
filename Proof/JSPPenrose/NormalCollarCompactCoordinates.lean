import JSPPenrose.NormalCollarCompactData
import JSPPenrose.PullbackCoordinateFields
import JSPPenrose.NormalCollarMeanCurvature
import JSPPenrose.CompactCollarCoordinateForms

/-!
The original normal-collar coordinate fields coincide with the fields of
the actual compact pullback. The common compact chart uses the same time.
-/

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [Fact (left < right)]

omit [T2Space M] in
theorem differential_zero {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data)
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hzero : ∀ point, collar (0, point) = surface.map point)
    (hvelocity : ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => collar (parameter, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normal.value point)))
    (point : S) (hsource : ((0 : ℝ), point) ∈ collar.source)
    (vector : ℝ × SurfaceTangent point) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) collar (0, point) vector =
      vector.1 • normal.value point + surface.differential point vector.2 := by
  have hsmooth := (hforward (0, point) hsource).contMDiffAt
    (collar.open_source.mem_nhds hsource)
  have htimePath : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun parameter : ℝ => (parameter, point)) 0
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] SurfaceTangent point)) :=
    (hasMFDerivAt_id (0 : ℝ)).prodMk (hasMFDerivAt_const point (0 : ℝ))
  have htimeChain := hsmooth.mdifferentiableAt (by simp) |>.hasMFDerivAt.comp 0 htimePath
  have htime : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) collar (0, point) (1, 0) =
      normal.value point := by
    have heq := hasMFDerivAt_unique htimeChain (hvelocity point)
    have e := congrArg (fun linear : ℝ →L[ℝ] SpatialTangent (surface.map point) => linear 1) heq
    change mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) collar (0, point) (1, 0) =
        (1:ℝ) • normal.value point at e
    rwa [one_smul] at e
  have hspacePath : HasMFDerivAt (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun other : S => ((0 : ℝ), other)) point
      ((0 : SurfaceTangent point →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ (SurfaceTangent point))) :=
    (hasMFDerivAt_const (0 : ℝ) point).prodMk (hasMFDerivAt_id point)
  have hspaceChain := hsmooth.mdifferentiableAt (by simp) |>.hasMFDerivAt.comp point hspacePath
  have hzeroFunction : (collar ∘ Prod.mk (0:ℝ)) = surface.map := funext hzero
  rw [hzeroFunction] at hspaceChain
  have hspace : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) collar (0, point) (0, vector.2) =
      surface.differential point vector.2 := by
    exact congrArg (fun linear : SurfaceTangent point →L[ℝ] SpatialTangent (surface.map point) =>
      linear vector.2) (hasMFDerivAt_unique hspaceChain
        (surface.smoothEmbedding.contMDiff.mdifferentiableAt (by simp) |>.hasMFDerivAt))
  have hsplit : vector = vector.1 • ((1 : ℝ), (0 : SurfaceTangent point)) + (0, vector.2) := by
    apply Prod.ext <;> simp
  conv_lhs => rw [hsplit, map_add, map_smul, htime, hspace]

omit [IsManifold (𝓡 2) ∞ S] in
theorem productChart_inverse (center : S) (coordinate : SpatialPoint) :
    (NormalCollarChart.productChart center).symm coordinate =
      (coordinate 0, (chartAt SurfacePoint center).symm (BoundaryModel.projection coordinate)) := by
  apply Prod.ext
  · exact NormalCollarChart.productChart_symm_time center coordinate
  · rfl

omit [T2Space M] in
theorem compactMap_inverse_chart (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (center : S) (coordinate : SpatialPoint) (hleft : left < coordinate 0)
    (hright : coordinate 0 < right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    compactMap collar ((ProductCollar.interiorChart (left:=left) (right:=right) center).chart.symm coordinate) =
      (NormalCollarChart.chart collar hforward hbackward center).chart.symm coordinate := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
    ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  change collar (Prod.swap (ProductCollar.rechartedInclusion
      ((ProductCollar.interiorChart (left:=left) (right:=right) center).chart.symm coordinate))) =
    collar ((NormalCollarChart.productChart center).symm coordinate)
  rw [ProductCollar.inclusion_inverseChart_value center hleft hright, productChart_inverse]
  rfl

omit [T2Space M] in
theorem compact_coordinate_fields [CompactSpace S]
    (data : SmoothInitialData M) (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (center : S) (coordinate : SpatialPoint)
    (hleaf : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target)
    (hleft : left < coordinate 0) (hright : coordinate 0 < right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    let compactChart := ProductCollar.interiorChart (left := left) (right := right) center
    let ambientChart := NormalCollarChart.chart collar hforward hbackward center
    let pulled := compactInitialData data collar hforward hbackward hcontained
    compactChart.metricInCoordinates pulled coordinate = ambientChart.metricInCoordinates data coordinate ∧
      compactChart.tensorInCoordinates pulled coordinate = ambientChart.tensorInCoordinates data coordinate := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
    ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  let compactChart := ProductCollar.interiorChart (left := left) (right := right) center
  let ambientChart := NormalCollarChart.chart collar hforward hbackward center
  have htarget : coordinate ∈ compactChart.chart.target := by
    rw [ProductCollar.interiorChart_target]
    exact ⟨hleaf, hleft, hright⟩
  have hagreement : (compactMap collar ∘ compactChart.chart.symm) =ᶠ[𝓝 coordinate]
      ambientChart.chart.symm := by
    filter_upwards [compactChart.chart.open_target.mem_nhds htarget] with other hother
    rw [ProductCollar.interiorChart_target] at hother
    exact compactMap_inverse_chart collar hforward hbackward center other hother.2.1 hother.2.2
  exact compactChart.pullback_coordinate_fields ambientChart data (compactMap collar)
    (compactMap_smooth collar hforward hcontained)
    (compactMap_differential_injective collar hforward hbackward hcontained)
    ProductCollar.compactHalfSpace_boundary_compact coordinate htarget hagreement

omit [T2Space M] in
theorem compact_coordinate_germs [CompactSpace S]
    (data : SmoothInitialData M) (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (center : S) (coordinate : SpatialPoint)
    (hleaf : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target)
    (hleft : left < coordinate 0) (hright : coordinate 0 < right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    let compactChart := ProductCollar.interiorChart (left := left) (right := right) center
    let ambientChart := NormalCollarChart.chart collar hforward hbackward center
    let pulled := compactInitialData data collar hforward hbackward hcontained
    compactChart.metricInCoordinates pulled =ᶠ[𝓝 coordinate] ambientChart.metricInCoordinates data ∧
      compactChart.tensorInCoordinates pulled =ᶠ[𝓝 coordinate] ambientChart.tensorInCoordinates data := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
    ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  let compactChart := ProductCollar.interiorChart (left := left) (right := right) center
  have htarget : coordinate ∈ compactChart.chart.target := by
    rw [ProductCollar.interiorChart_target]
    exact ⟨hleaf, hleft, hright⟩
  have hfields : ∀ᶠ other in 𝓝 coordinate,
      compactChart.metricInCoordinates (compactInitialData data collar hforward hbackward hcontained) other =
          (NormalCollarChart.chart collar hforward hbackward center).metricInCoordinates data other ∧
        compactChart.tensorInCoordinates (compactInitialData data collar hforward hbackward hcontained) other =
          (NormalCollarChart.chart collar hforward hbackward center).tensorInCoordinates data other := by
    filter_upwards [compactChart.chart.open_target.mem_nhds htarget] with other hother
    rw [ProductCollar.interiorChart_target] at hother
    exact compact_coordinate_fields data collar hforward hbackward hcontained center other
      hother.1 hother.2.1 hother.2.2
  exact ⟨hfields.mono (fun _ h => h.1), hfields.mono (fun _ h => h.2)⟩

theorem compact_coordinate_time (center : S) (coordinate : SpatialPoint)
    (hleft : left < coordinate 0) (hright : coordinate 0 < right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    compactTime ((ProductCollar.interiorChart (left:=left) (right:=right) center).chart.symm coordinate) = coordinate 0 := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
    ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  have hvalue := ProductCollar.inclusion_inverseChart_value (left := left) (right := right)
    center hleft hright
  exact congrArg Prod.snd hvalue

omit [T2Space M] in
theorem compact_metric_normal_row [CompactSpace S]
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
    (hleft : left < 0) (hright : 0 < right)
    (center point : S) (hpoint : point ∈ (chartAt SurfacePoint center).source)
    (index : SpatialIndex) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    (ProductCollar.interiorChart (left:=left) (right:=right) center).metricInCoordinates
      (compactInitialData data collar hforward hbackward hcontained)
      (CollarCoordinates.leafInclusion 0 (chartAt SurfacePoint center point)) 0 index =
        if index = 0 then 1 else 0 := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
    ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  have hleaf : BoundaryModel.projection
      (CollarCoordinates.leafInclusion 0 (chartAt SurfacePoint center point)) ∈
        (chartAt SurfacePoint center).target := by
    simpa only [CollarCoordinates.leafInclusion, map_add, BoundaryModel.projection_inclusion,
      map_zero, zero_smul, add_zero, zero_add] using (chartAt SurfacePoint center).map_source hpoint
  have hfields := compact_coordinate_fields data collar hforward hbackward hcontained center
    (CollarCoordinates.leafInclusion 0 (chartAt SurfacePoint center point)) hleaf
      (by simpa only [CollarCoordinates.leafInclusion_zero] using hleft)
      (by simpa only [CollarCoordinates.leafInclusion_zero] using hright)
  rw [hfields.1]
  exact NormalCollarChart.metric_normal_row normal collar hforward hbackward hzero hvelocity
    center point hpoint (hcontained (point, ⟨0, hleft.le, hright.le⟩)) index

omit [T2Space M] in
theorem compact_meanCurvature [CompactSpace S]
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
    (hleft : left < 0) (hright : 0 < right)
    (center point : S) (hpoint : point ∈ (chartAt SurfacePoint center).source) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    let chart := ProductCollar.interiorChart (left := left) (right := right) center
    let pulled := compactInitialData data collar hforward hbackward hcontained
    let coordinate := CollarCoordinates.leafInclusion 0 (chartAt SurfacePoint center point)
    normal.meanCurvature point = CollarCoordinates.gaussianNormalTrace
      (fun first second => chart.metricInCoordinates pulled coordinate first.succ second.succ)
      (fun first second => partialDerivative 0
        (fun other => chart.metricInCoordinates pulled other first.succ second.succ) coordinate) / 2 := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
    ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  let chart := ProductCollar.interiorChart (left := left) (right := right) center
  let pulled := compactInitialData data collar hforward hbackward hcontained
  let ambient := NormalCollarChart.chart collar hforward hbackward center
  let coordinate := CollarCoordinates.leafInclusion 0 (chartAt SurfacePoint center point)
  have hleaf : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target := by
    simpa only [coordinate, CollarCoordinates.leafInclusion, map_add, BoundaryModel.projection_inclusion,
      map_zero, zero_smul, add_zero, zero_add] using (chartAt SurfacePoint center).map_source hpoint
  have hgerms := (compact_coordinate_germs data collar hforward hbackward hcontained center
    coordinate hleaf (by simpa only [coordinate,CollarCoordinates.leafInclusion_zero] using hleft)
      (by simpa only [coordinate,CollarCoordinates.leafInclusion_zero] using hright)).1
  have hmetric := hgerms.self_of_nhds
  have hderivative (first second : Fin 2) :
      partialDerivative 0 (fun other => chart.metricInCoordinates pulled other first.succ second.succ) coordinate =
        partialDerivative 0 (fun other => ambient.metricInCoordinates data other first.succ second.succ) coordinate := by
    have hentry : (fun other => chart.metricInCoordinates pulled other first.succ second.succ) =ᶠ[𝓝 coordinate]
        (fun other => ambient.metricInCoordinates data other first.succ second.succ) :=
      hgerms.mono (fun _ h => congrArg (fun matrix : CovariantTensor => matrix first.succ second.succ) h)
    exact congrArg (fun derivative => derivative (spatialDirection 0)) (hentry.fderiv_eq (𝕜 := ℝ))
  have hmean := NormalCollarChart.meanCurvature normal collar hforward hbackward hzero hvelocity
    (fun other => hcontained (other, ⟨0, hleft.le, hright.le⟩)) center point hpoint
  have hvalues : (fun first second : Fin 2 =>
      chart.metricInCoordinates pulled coordinate first.succ second.succ) =
      (fun first second : Fin 2 => ambient.metricInCoordinates data coordinate first.succ second.succ) := by
    funext first second
    exact congrArg (fun matrix : CovariantTensor => matrix first.succ second.succ) hmetric
  have hderivatives : (fun first second : Fin 2 => partialDerivative 0
      (fun other => chart.metricInCoordinates pulled other first.succ second.succ) coordinate) =
      (fun first second : Fin 2 => partialDerivative 0
        (fun other => ambient.metricInCoordinates data other first.succ second.succ) coordinate) := by
    funext first second
    exact hderivative first second
  exact hmean.trans (congrArg₂ (fun g t : CollarCoordinates.LeafMatrix =>
    CollarCoordinates.gaussianNormalTrace g t / 2) hvalues.symm hderivatives.symm)

end

end JSPPenrose.NormalCollarData
