import JSPPenrose.ProductCollarScalarCoordinates
import JSPPenrose.SurfaceVectorDivergenceCoordinates

/-!
The collar's mixed tensor entries are the coordinate covector of the
time-dependent reference surface field. The identities retain both
their joint smoothness and their exact behavior on each time slice.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem separatedField_joint_smooth (amplitude : ℝ → ℝ) (field : SurfaceVectorField S)
    (hamplitude : ContDiff ℝ ∞ amplitude)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    ContMDiff model (𝓡 2).tangent ∞
      (fun point : S × ℝ => TotalSpace.mk' SurfacePoint point.1 (amplitude point.2 • field point.1)) := by
  have hscalar := hamplitude.comp_contMDiff
    (contMDiff_snd : ContMDiff model 𝓘(ℝ, ℝ) ∞ (@Prod.snd S ℝ))
  have hpulled := hfield.comp
    (contMDiff_fst : ContMDiff model (𝓡 2) ∞ (@Prod.fst S ℝ))
  intro point
  let trivialization := trivializationAt SurfacePoint (SurfaceTangent : S → Type _) point.1
  have hcoordinates := (contMDiffAt_totalSpace_iff.mp (hpulled.contMDiffAt (x := point))).2
  apply contMDiffAt_totalSpace_iff.mpr
  refine ⟨contMDiff_fst.contMDiffAt, ?_⟩
  apply (hscalar.contMDiffAt.smul hcoordinates).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    (trivialization.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))] with other hother
  change (trivialization (TotalSpace.mk' SurfacePoint other.1
      (amplitude other.2 • field other.1))).2 =
    amplitude other.2 • (trivialization (TotalSpace.mk' SurfacePoint other.1 (field other.1))).2
  exact (trivialization.linear ℝ hother).2 (amplitude other.2) (field other.1)

theorem field_slice_smooth
    {field : (point : S × ℝ) → SurfaceTangent point.1}
    (hfield : ContMDiff model (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point.1 (field point))) (time : ℝ) :
    ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint (E:=SurfaceTangent) point (field (point, time))) :=
  hfield.comp (contMDiff_id.prodMk contMDiff_const)

omit [IsManifold (𝓡 2) ∞ S] in
theorem scalar_slice_smooth {function : S × ℝ → ℝ}
    (hfunction : ContMDiff model 𝓘(ℝ, ℝ) ∞ function) (time : ℝ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun point => function (point, time)) :=
  hfunction.comp (contMDiff_id.prodMk contMDiff_const)

theorem mixedCoordinates_contDiffAt (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) {field : (point : S × ℝ) → SurfaceTangent point.1}
    (hfield : ContMDiff model (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
    {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target) :
    ContDiffAt ℝ ∞ (mixedCoordinates surface data center field) coordinate := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡 2) ∞ SurfacePoint (SurfaceTangent : S → Type _) :=
    ⟨surface.inducedMetric data, surface.inducedMetric_contMDiff data, fun _ _ _ => rfl⟩
  let point := coordinatePoint center coordinate
  have hsource : point.1 ∈ (chartAt SurfacePoint center).source :=
    (chartAt SurfacePoint center).map_target hcoordinate
  have hinverse := coordinatePoint_smoothAt center hcoordinate
  apply contDiffAt_pi.mpr
  intro index
  have hvector : ContMDiffAt model (𝓡 2).tangent ∞
      (fun other : S × ℝ => TotalSpace.mk' SurfacePoint other.1
        (EmbeddedSurface.surfaceCoordinateVector center index other.1)) point :=
    (EmbeddedSurface.surfaceCoordinateVector_smoothAt center index hsource).comp point contMDiffAt_fst
  exact ((hfield.contMDiffAt.inner_bundle hvector).comp coordinate hinverse).contDiffAt

set_option maxHeartbeats 840000 in
theorem mixedCoordinates_leafRestriction (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (field : (point : S × ℝ) → SurfaceTangent point.1) (time : ℝ) :
    CollarCoordinates.leafRestriction time (mixedCoordinates surface data center field) =
      surface.surfaceVectorCovector data center (fun point => field (point, time)) := by
  funext point index
  have hprojection : BoundaryModel.projection (CollarCoordinates.leafInclusion time point) = point := by
    ext index
    exact CollarCoordinates.leafInclusion_succ time point index
  have hpt : coordinatePoint center (CollarCoordinates.leafInclusion time point) =
      ((chartAt SurfacePoint center).symm point, time) := by
    unfold coordinatePoint
    rw [hprojection, CollarCoordinates.leafInclusion_zero]
  simp only [CollarCoordinates.leafRestriction, Function.comp_apply]
  unfold mixedCoordinates
  rw [hpt]
  rfl

theorem mixedCoordinates_separated (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (field : SurfaceVectorField S) (amplitude : ℝ → ℝ) :
    mixedCoordinates surface data center (fun point => amplitude point.2 • field point.1) =
      fun coordinate index => amplitude (coordinate 0) *
        surface.surfaceVectorCovector data center field (BoundaryModel.projection coordinate) index := by
  funext coordinate index
  simp only [mixedCoordinates, coordinatePoint, EmbeddedSurface.surfaceVectorCovector]
  erw [map_smul (surface.inducedMetric data ((chartAt SurfacePoint center).symm (BoundaryModel.projection coordinate)))]
  rfl

theorem mixedCoordinates_separated_time_derivative (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    {amplitude : ℝ → ℝ} {coordinate : SpatialPoint}
    (hamplitude : DifferentiableAt ℝ amplitude (coordinate 0))
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target)
    (index : Fin 2) :
    partialDerivative 0
        (fun other => mixedCoordinates surface data center
          (fun point => amplitude point.2 • field point.1) other index) coordinate =
      deriv amplitude (coordinate 0) *
        surface.surfaceVectorCovector data center field (BoundaryModel.projection coordinate) index := by
  rw [mixedCoordinates_separated]
  let component := fun point : SurfacePoint => surface.surfaceVectorCovector data center field point index
  have hcomponent : DifferentiableAt ℝ component (BoundaryModel.projection coordinate) :=
    ((contDiffAt_pi.mp (surface.surfaceVectorCovector_contDiffAt data center field hfield hcoordinate))
      index).differentiableAt (by simp)
  have hspatial := hcomponent.comp coordinate BoundaryModel.projection.differentiableAt
  have htime := hamplitude.hasFDerivAt.comp coordinate (EuclideanSpace.proj (0 : SpatialIndex) : SpatialPoint →L[ℝ] ℝ).hasFDerivAt
  have hzero : partialDerivative 0 (component ∘ BoundaryModel.projection) coordinate = 0 := by
    have hprojection : BoundaryModel.projection (spatialDirection 0) = 0 := by
      ext other
      simp [BoundaryModel.projection_apply, spatialDirection]
    unfold partialDerivative
    rw [(hcomponent.hasFDerivAt.comp coordinate BoundaryModel.projection.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, hprojection, map_zero]
  have htimePartial : partialDerivative 0 (fun other : SpatialPoint => amplitude (other 0)) coordinate =
      deriv amplitude (coordinate 0) := by
    unfold partialDerivative
    erw [htime.fderiv, ContinuousLinearMap.comp_apply]
    have hnormal : (EuclideanSpace.proj (0 : SpatialIndex) : SpatialPoint →L[ℝ] ℝ) (spatialDirection 0) = 1 := by
      simp [spatialDirection]
    rw [hnormal]
    rfl
  change partialDerivative 0 (fun other => amplitude (other 0) *
    (component ∘ BoundaryModel.projection) other) coordinate = _
  erw [partialDerivative_mul htime.differentiableAt hspatial, htimePartial, hzero,
    mul_zero, add_zero]
  rfl

end

end JSPPenrose.ProductCollar
