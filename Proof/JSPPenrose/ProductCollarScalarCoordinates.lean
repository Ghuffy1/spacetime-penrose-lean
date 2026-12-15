import JSPPenrose.ProductCollarCoordinateForms
import JSPPenrose.CollarConstraintIdentities

/-!
Smooth native collar scalars in the actual time-first coordinates.
The normal partial is the time derivative and the tangential partials
are the derivatives of the corresponding fixed-time surface function.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem coordinatePoint_smoothAt (center : S) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target) :
    ContMDiffAt 𝓘(ℝ, SpatialPoint) model ∞ (coordinatePoint center) coordinate := by
  have hinverse := (contMDiffOn_chart_symm (I := 𝓡 2) (x := center) (n := ∞)).contMDiffAt
    ((chartAt SurfacePoint center).open_target.mem_nhds hcoordinate)
  have hleaf := hinverse.comp coordinate BoundaryModel.projection.contDiff.contMDiff.contMDiffAt
  have htime := (((EuclideanSpace.proj (0 : SpatialIndex) : SpatialPoint →L[ℝ] ℝ).contDiff (n:=∞)).contMDiff.contMDiffAt (x:=coordinate))
  exact hleaf.prodMk htime

theorem scalarCoordinates_contDiffAt (center : S) {function : S × ℝ → ℝ}
    (hfunction : ContMDiff model 𝓘(ℝ, ℝ) ∞ function) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target) :
    ContDiffAt ℝ ∞ (scalarCoordinates center function) coordinate :=
  (hfunction.contMDiffAt.comp coordinate (coordinatePoint_smoothAt center hcoordinate)).contDiffAt

theorem coordinatePoint_differential (center : S) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target)
    (vector : SpatialPoint) :
    mfderiv 𝓘(ℝ, SpatialPoint) model (coordinatePoint center) coordinate vector =
      (EmbeddedSurface.chartInverseDifferential center (BoundaryModel.projection coordinate)
        (BoundaryModel.projection vector), vector 0) := by
  have hinverse := ((contMDiffOn_chart_symm (I := 𝓡 2) (x := center) (n := ∞)).contMDiffAt
    ((chartAt SurfacePoint center).open_target.mem_nhds hcoordinate)).mdifferentiableAt (by simp)
  have hprojection := ((BoundaryModel.projection.contDiff (n:=∞)).contMDiff.contMDiffAt (x:=coordinate)).mdifferentiableAt (by simp)
  have htime := (((EuclideanSpace.proj (0 : SpatialIndex) : SpatialPoint →L[ℝ] ℝ).contDiff (n:=∞)).contMDiff.contMDiffAt (x:=coordinate)).mdifferentiableAt (by simp)
  change mfderiv 𝓘(ℝ, SpatialPoint) model
    (fun other => ((chartAt SurfacePoint center).symm (BoundaryModel.projection other), other 0))
      coordinate vector = _
  erw [mfderiv_prodMk (hinverse.comp coordinate hprojection) htime,
    mfderiv_comp coordinate hinverse hprojection, mfderiv_eq_fderiv,
    BoundaryModel.projection.fderiv]
  apply Prod.ext
  · rfl
  · change mfderiv 𝓘(ℝ, SpatialPoint) 𝓘(ℝ, ℝ)
      (EuclideanSpace.proj (0 : SpatialIndex) : SpatialPoint →L[ℝ] ℝ) coordinate vector = vector 0
    rw [mfderiv_eq_fderiv, (EuclideanSpace.proj (0 : SpatialIndex) : SpatialPoint →L[ℝ] ℝ).fderiv]
    rfl

theorem coordinatePoint_differential_time (center : S) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target) :
    mfderiv 𝓘(ℝ, SpatialPoint) model (coordinatePoint center) coordinate (spatialDirection 0) =
      timeField (coordinatePoint center coordinate) := by
  rw [coordinatePoint_differential center hcoordinate]
  have hprojection : BoundaryModel.projection (spatialDirection 0) = 0 := by
    ext index
    simp [BoundaryModel.projection_apply, spatialDirection]
  rw [hprojection, map_zero]
  apply Prod.ext
  · rfl
  · simp [spatialDirection, timeField]

theorem coordinatePoint_differential_tangent (center : S) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target)
    (index : Fin 2) :
    mfderiv 𝓘(ℝ, SpatialPoint) model (coordinatePoint center) coordinate (spatialDirection index.succ) =
      leafLift (EmbeddedSurface.surfaceCoordinateVector center index) (coordinatePoint center coordinate) := by
  rw [coordinatePoint_differential center hcoordinate]
  have hprojection : BoundaryModel.projection (spatialDirection index.succ) =
      SurfaceCalculus.direction index := by
    ext other
    simp [BoundaryModel.projection_apply, spatialDirection, SurfaceCalculus.direction]
  rw [hprojection, ← EmbeddedSurface.surfaceCoordinateVector_in_chart center index hcoordinate]
  apply Prod.ext
  · rfl
  · simp [spatialDirection, leafLift]

theorem scalarCoordinates_partial_time (center : S) {function : S × ℝ → ℝ}
    (hfunction : ContMDiff model 𝓘(ℝ, ℝ) ∞ function) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target) :
    partialDerivative 0 (scalarCoordinates center function) coordinate =
      deriv (fun time => function (((chartAt SurfacePoint center).symm
        (BoundaryModel.projection coordinate)), time)) (coordinate 0) := by
  have hchain := mvfderiv_comp_apply coordinate (hfunction.mdifferentiableAt (by simp))
    ((coordinatePoint_smoothAt center hcoordinate).mdifferentiableAt (by simp)) (spatialDirection 0)
  rw [coordinatePoint_differential_time center hcoordinate,
    mvfderiv_timeField (hfunction.mdifferentiableAt (by simp)), mvfderiv_eq_fderiv] at hchain
  exact hchain

theorem scalarCoordinates_partial_tangent (center : S) {function : S × ℝ → ℝ}
    (hfunction : ContMDiff model 𝓘(ℝ, ℝ) ∞ function) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target)
    (index : Fin 2) :
    partialDerivative index.succ (scalarCoordinates center function) coordinate =
      SurfaceCalculus.partialDerivative index
        ((fun point => function (point, coordinate 0)) ∘ (chartAt SurfacePoint center).symm)
          (BoundaryModel.projection coordinate) := by
  have hchain := mvfderiv_comp_apply coordinate (hfunction.mdifferentiableAt (by simp))
    ((coordinatePoint_smoothAt center hcoordinate).mdifferentiableAt (by simp)) (spatialDirection index.succ)
  rw [coordinatePoint_differential_tangent center hcoordinate index,
    mvfderiv_leafLift (hfunction.mdifferentiableAt (by simp))] at hchain
  have hslice : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ)
      (fun point => function (point, coordinate 0))
        ((chartAt SurfacePoint center).symm (BoundaryModel.projection coordinate)) :=
    (hfunction.mdifferentiableAt (by simp)).comp _ (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  erw [EmbeddedSurface.surfaceCoordinateVector_derivative center index hcoordinate hslice,
    mvfderiv_eq_fderiv] at hchain
  exact hchain

omit [IsManifold (𝓡 2) ∞ S] in
theorem scalarCoordinates_timeFunction (center : S) (function : ℝ → ℝ) :
    scalarCoordinates center (fun pair : S × ℝ => function pair.2) =
      CollarCoordinates.timeFunction function := rfl

omit [IsManifold (𝓡 2) ∞ S] in
theorem scalarCoordinates_leafRestriction (center : S) (function : S × ℝ → ℝ) (time : ℝ) :
    CollarCoordinates.leafRestriction time (scalarCoordinates center function) =
      ((fun point => function (point, time)) ∘ (chartAt SurfacePoint center).symm) := by
  funext point
  have hprojection : BoundaryModel.projection (CollarCoordinates.leafInclusion time point) = point := by
    ext index
    exact CollarCoordinates.leafInclusion_succ time point index
  simp only [CollarCoordinates.leafRestriction, scalarCoordinates, Function.comp_apply,
    coordinatePoint, hprojection, CollarCoordinates.leafInclusion_zero]

end

end JSPPenrose.ProductCollar
