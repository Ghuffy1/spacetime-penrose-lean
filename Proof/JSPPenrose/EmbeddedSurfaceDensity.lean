module

public import JSPPenrose.EmbeddedSurfaceMetric
public import JSPPenrose.HausdorffVolume
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
The surface metric density in a surface chart is positive and smooth.
It is the norm determinant of the actual surface differential composed
with the inverse tangent chart.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Matrix MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology Bundle

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

/-- The inverse tangent chart followed by the differential of the embedding. -/
def coordinateDifferential (surface : EmbeddedSurface M S) (center point : S) :
    SurfacePoint →L[ℝ] SpatialTangent (surface.map point) :=
  (surface.differential point).comp
    ((trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).symmL ℝ point)

/-- The two-by-two induced metric in the tangent trivialization at `center`. -/
def coordinateMetric (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center point : S) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => data.metric.inner (surface.map point)
    (surface.coordinateDifferential center point (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (surface.coordinateDifferential center point (EuclideanSpace.basisFun (Fin 2) ℝ j))

def coordinateAreaDensity (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center point : S) : ℝ :=
  Real.sqrt (surface.coordinateMetric data center point).det

theorem coordinateDifferential_injective (surface : EmbeddedSurface M S) (center point : S)
    (hpoint : point ∈
      (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).baseSet) :
    Function.Injective (surface.coordinateDifferential center point) := by
  apply (surface.differential_injective point).comp
  intro v w h
  let chartMap := (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).continuousLinearMapAt ℝ point
  have h' := congrArg chartMap h
  change (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).continuousLinearMapAt
      ℝ point ((trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).symmL
        ℝ point v) =
    (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).continuousLinearMapAt
      ℝ point ((trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).symmL
        ℝ point w) at h'
  simpa only [Trivialization.continuousLinearMapAt_symmL
    (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center) hpoint] using h'

/-- The coordinate metric is positive definite on the genuine chart source. -/
theorem coordinateMetric_posDef (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center point : S) (hpoint : point ∈
      (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).baseSet) :
    (surface.coordinateMetric data center point).PosDef := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  have hindependent := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.map'
    (surface.coordinateDifferential center point).toLinearMap
    (LinearMap.ker_eq_bot.mpr (surface.coordinateDifferential_injective center point hpoint))
  exact Matrix.posDef_gram_of_linearIndependent hindependent

/-- Constant coordinate tangent vectors give smooth local surface vector fields. -/
theorem contMDiffAt_coordinateVector (center point : S) (vector : SurfacePoint)
    (hpoint : point ∈
      (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).baseSet) :
    ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, SurfacePoint)) ∞
      (fun y => TotalSpace.mk' SurfacePoint y
        ((trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).symmL ℝ y vector))
      point := by
  have hconstant : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, SurfacePoint)) ∞
      (fun y => TotalSpace.mk' SurfacePoint (E := Bundle.Trivial S SurfacePoint) y vector)
      point :=
    contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id, contMDiffAt_const⟩
  have hinverse : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, SurfacePoint →L[ℝ] SurfacePoint)) ∞
      (fun y : S => TotalSpace.mk' (SurfacePoint →L[ℝ] SurfacePoint)
        (E := fun x : S => SurfacePoint →L[ℝ] SurfaceTangent x) y
        ((trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).symmL ℝ y)) point :=
    (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).contMDiffAt_symmL
      (IB := 𝓡 2) (n := ∞) hpoint
  exact hinverse.clm_bundle_apply hconstant

theorem coordinateMetric_entry_contMDiffAt (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center point : S) (i j : Fin 2)
    (hpoint : point ∈
      (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).baseSet) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞
      (fun y => surface.coordinateMetric data center y i j) point := by
  exact surface.contMDiffAt_inducedMetric_apply data
    (contMDiffAt_coordinateVector center point (EuclideanSpace.basisFun (Fin 2) ℝ i) hpoint)
    (contMDiffAt_coordinateVector center point (EuclideanSpace.basisFun (Fin 2) ℝ j) hpoint)

theorem coordinateAreaDensity_pos (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center point : S) (hpoint : point ∈
      (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).baseSet) :
    0 < surface.coordinateAreaDensity data center point :=
  Real.sqrt_pos.mpr (surface.coordinateMetric_posDef data center point hpoint).det_pos

/-- The positive determinant density is smooth on the surface chart. -/
theorem coordinateAreaDensity_contMDiffAt (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center point : S) (hpoint : point ∈
      (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).baseSet) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (surface.coordinateAreaDensity data center) point := by
  have hentry := surface.coordinateMetric_entry_contMDiffAt data center point
  have hdet : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞
      (fun y => (surface.coordinateMetric data center y).det) point := by
    simpa only [Matrix.det_fin_two, Pi.mul_apply, Pi.sub_apply] using!
      ((hentry 0 0 hpoint).mul (hentry 1 1 hpoint)).sub
        ((hentry 0 1 hpoint).mul (hentry 1 0 hpoint))
  simpa +instances only [coordinateAreaDensity, Function.comp_apply] using!
    (Real.contDiffAt_sqrt (x := (surface.coordinateMetric data center point).det) (n := ∞)
      (surface.coordinateMetric_posDef data center point hpoint).det_pos.ne').comp_contMDiffAt
        (f := fun y : S => (surface.coordinateMetric data center y).det) hdet

/-- The density uses the ambient metric and the actual embedding derivative. -/
theorem coordinateDifferential_normDet (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center point : S) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    (surface.coordinateDifferential center point).toLinearMap.normDet =
      surface.coordinateAreaDensity data center point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let derivative := (surface.coordinateDifferential center point).toLinearMap
  have hgram : Matrix.gram ℝ
      (fun i => derivative (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      surface.coordinateMetric data center point := by
    ext i j
    rfl
  have hsquare := derivative.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin 2) ℝ)
  rw [hgram] at hsquare
  change derivative.normDet = Real.sqrt (surface.coordinateMetric data center point).det
  rw [← hsquare]
  exact (Real.sqrt_sq derivative.normDet_nonneg).symm

/-- The normalized two-dimensional measure of the linearized surface is calibrated by its density. -/
theorem coordinateDifferential_area (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center point : S) (region : Set SurfacePoint) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    letI : MeasurableSpace (SpatialTangent (surface.map point)) := borel _
    letI : BorelSpace (SpatialTangent (surface.map point)) := ⟨rfl⟩
    GeometricMeasure.ofDimension 2 (SpatialTangent (surface.map point))
        ((surface.coordinateDifferential center point) '' region) =
      ENNReal.ofReal (surface.coordinateAreaDensity data center point) * volume region := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : MeasurableSpace (SpatialTangent (surface.map point)) := borel _
  letI : BorelSpace (SpatialTangent (surface.map point)) := ⟨rfl⟩
  have h := (surface.coordinateDifferential center point).toLinearMap
    |>.euclideanHausdorffMeasure_image_eq_normDet_mul_volume region
  rw [surface.coordinateDifferential_normDet data center point] at h
  simpa +instances only [GeometricMeasure.ofDimension, SurfacePoint, finrank_euclideanSpace,
    Fintype.card_fin, ContinuousLinearMap.coe_coe] using! h

end

end JSPPenrose.EmbeddedSurface
