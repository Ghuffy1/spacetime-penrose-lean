module

public import JSPPenrose.EmbeddedSurfaceDensity
public import JSPPenrose.NormalizedVolume
public import JSPPenrose.NormDetJacobian

/-!
Coordinate Jacobians for the intrinsic induced surface metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology Bundle NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

def chartAreaDensity (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (point : SurfacePoint) : ℝ :=
  surface.coordinateAreaDensity data center ((extChartAt (𝓡 2) center).symm point)

def chartInverseDifferential (center : S) (point : SurfacePoint) :
    SurfacePoint →L[ℝ] SurfaceTangent ((extChartAt (𝓡 2) center).symm point) :=
  mfderiv 𝓘(ℝ, SurfacePoint) (𝓡 2) (extChartAt (𝓡 2) center).symm point

theorem chartInverseDifferential_eq_symmL (center : S) {point : SurfacePoint}
    (hpoint : point ∈ (extChartAt (𝓡 2) center).target) :
    chartInverseDifferential center point =
      (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).symmL ℝ
        ((extChartAt (𝓡 2) center).symm point) := by
  have hsource : (extChartAt (𝓡 2) center).symm point ∈
      (chartAt SurfacePoint center).source := by
    simpa only [extChartAt_source] using (extChartAt (𝓡 2) center).map_target hpoint
  have h := TangentBundle.symmL_trivializationAt (I := 𝓡 2) hsource
  rw [(extChartAt (𝓡 2) center).right_inv hpoint, (𝓡 2).range_eq_univ,
    mfderivWithin_univ] at h
  exact h.symm

theorem chartAreaDensity_pos (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) {point : SurfacePoint} (hpoint : point ∈ (extChartAt (𝓡 2) center).target) :
    0 < surface.chartAreaDensity data center point := by
  apply surface.coordinateAreaDensity_pos
  simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
    (extChartAt (𝓡 2) center).map_target hpoint

theorem chartAreaDensity_contDiffAt (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) {point : SurfacePoint} (hpoint : point ∈ (extChartAt (𝓡 2) center).target) :
    ContDiffAt ℝ ∞ (surface.chartAreaDensity data center) point := by
  have hsource : (extChartAt (𝓡 2) center).symm point ∈
      (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡 2) center).map_target hpoint
  have hinverse : ContMDiffAt 𝓘(ℝ, SurfacePoint) (𝓡 2) ∞
      (extChartAt (𝓡 2) center).symm point :=
    (contMDiffOn_extChartAt_symm center point hpoint).contMDiffAt
      (extChartAt_target_mem_nhds' hpoint)
  exact ((surface.coordinateAreaDensity_contMDiffAt data center _ hsource).comp
    point hinverse).contDiffAt

theorem chartInverseDifferential_normDet (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) {point : SurfacePoint}
    (hpoint : point ∈ (extChartAt (𝓡 2) center).target) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    (chartInverseDifferential center point).toLinearMap.normDet =
      surface.chartAreaDensity data center point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let derivative := (chartInverseDifferential center point).toLinearMap
  have hgram : Matrix.gram ℝ
      (fun i => derivative (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      surface.coordinateMetric data center ((extChartAt (𝓡 2) center).symm point) := by
    ext i j
    change surface.inducedMetric data ((extChartAt (𝓡 2) center).symm point)
      (chartInverseDifferential center point (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (chartInverseDifferential center point (EuclideanSpace.basisFun (Fin 2) ℝ j)) = _
    rw [chartInverseDifferential_eq_symmL center hpoint]
    rfl
  have hsquare := derivative.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin 2) ℝ)
  rw [hgram] at hsquare
  change derivative.normDet = Real.sqrt
    (surface.coordinateMetric data center ((extChartAt (𝓡 2) center).symm point)).det
  rw [← hsquare]
  exact (Real.sqrt_sq derivative.normDet_nonneg).symm

def chartNormalizedTransition (chartCenter : S) (center point : SurfacePoint) :
    SurfaceTangent ((extChartAt (𝓡 2) chartCenter).symm center) :=
  RiemannianVolume.normalizedChart (I := 𝓡 2)
    ((extChartAt (𝓡 2) chartCenter).symm center)
    ((extChartAt (𝓡 2) chartCenter).symm point)

theorem chartNormalizedTransition_contDiffAt (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (chartCenter : S) (center : SurfacePoint) {point : SurfacePoint}
    (hpoint : point ∈ (extChartAt (𝓡 2) chartCenter).target)
    (hchart : (extChartAt (𝓡 2) chartCenter).symm point ∈
      (extChartAt (𝓡 2) ((extChartAt (𝓡 2) chartCenter).symm center)).source) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    ContDiffAt ℝ 1 (chartNormalizedTransition chartCenter center) point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  have hnormal := RiemannianVolume.normalizedChart_smoothAt
    ((extChartAt (𝓡 2) chartCenter).symm center) hchart
  have hinverse : ContMDiffAt 𝓘(ℝ, SurfacePoint) (𝓡 2) 1
      (extChartAt (𝓡 2) chartCenter).symm point :=
    (contMDiffOn_extChartAt_symm chartCenter point hpoint).contMDiffAt
      (extChartAt_target_mem_nhds' hpoint)
  exact (hnormal.comp point hinverse).contDiffAt

theorem chartNormalizedTransition_fderiv_self (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (chartCenter : S) {center : SurfacePoint}
    (hcenter : center ∈ (extChartAt (𝓡 2) chartCenter).target) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    fderiv ℝ (chartNormalizedTransition chartCenter center) center =
      chartInverseDifferential chartCenter center := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  have hnormal := (RiemannianVolume.normalizedChart_smoothAt (I := 𝓡 2)
    ((extChartAt (𝓡 2) chartCenter).symm center)
    (mem_extChartAt_source _)).mdifferentiableAt one_ne_zero
  have hinverse := ((contMDiffOn_extChartAt_symm chartCenter center hcenter).contMDiffAt
    (extChartAt_target_mem_nhds' hcenter)).mdifferentiableAt one_ne_zero
  have h := mfderiv_comp center hnormal hinverse
  rw [RiemannianVolume.normalizedChart_mfderiv_self, ContinuousLinearMap.id_comp,
    mfderiv_eq_fderiv] at h
  exact h

theorem chartNormalizedTransition_volume (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (chartCenter : S) (center : SurfacePoint)
    {region : Set SurfacePoint} (hregion : MeasurableSet region)
    (htarget : region ⊆ (extChartAt (𝓡 2) chartCenter).target)
    (hchart : (extChartAt (𝓡 2) chartCenter).symm '' region ⊆
      (extChartAt (𝓡 2) ((extChartAt (𝓡 2) chartCenter).symm center)).source) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    letI : MeasurableSpace (SurfaceTangent ((extChartAt (𝓡 2) chartCenter).symm center)) := borel _
    letI : BorelSpace (SurfaceTangent ((extChartAt (𝓡 2) chartCenter).symm center)) := ⟨rfl⟩
    GeometricMeasure.ofDimension 2
        (SurfaceTangent ((extChartAt (𝓡 2) chartCenter).symm center))
        (chartNormalizedTransition chartCenter center '' region) =
      ∫⁻ point in region, ENNReal.ofReal
        (fderiv ℝ (chartNormalizedTransition chartCenter center) point).toLinearMap.normDet := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  letI : MeasurableSpace (SurfaceTangent ((extChartAt (𝓡 2) chartCenter).symm center)) := borel _
  letI : BorelSpace (SurfaceTangent ((extChartAt (𝓡 2) chartCenter).symm center)) := ⟨rfl⟩
  have hsmooth point hpoint := surface.chartNormalizedTransition_contDiffAt data chartCenter
    center (htarget hpoint) (hchart ⟨point, hpoint, rfl⟩)
  have hinjective : InjOn (chartNormalizedTransition chartCenter center) region := by
    intro first hfirst second hsecond hequal
    apply (extChartAt (𝓡 2) chartCenter).symm.injOn (htarget hfirst) (htarget hsecond)
    apply (extChartAt (𝓡 2) ((extChartAt (𝓡 2) chartCenter).symm center)).injOn
      (hchart ⟨first, hfirst, rfl⟩) (hchart ⟨second, hsecond, rfl⟩)
    exact (RiemannianVolume.chartLinearEquiv (I := 𝓡 2)
      ((extChartAt (𝓡 2) chartCenter).symm center)).symm.injective hequal
  have h := GeometricMeasure.lintegral_normDet_eq_volume_image
    (show Module.finrank ℝ SurfacePoint =
      Module.finrank ℝ (SurfaceTangent ((extChartAt (𝓡 2) chartCenter).symm center)) from rfl)
    hregion (fun point hpoint =>
      (hsmooth point hpoint).differentiableAt one_ne_zero |>.hasFDerivAt.hasFDerivWithinAt) hinjective
  simpa only [SurfacePoint, finrank_euclideanSpace_fin] using h.symm

end

end JSPPenrose.EmbeddedSurface
