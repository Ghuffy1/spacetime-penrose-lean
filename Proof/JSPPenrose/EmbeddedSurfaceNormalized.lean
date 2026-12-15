module

public import JSPPenrose.EmbeddedSurfaceLength
public import JSPPenrose.NormalizedChart
public import JSPPenrose.LocalImmersionArea
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
The surface embedding in metric-normalized charts has an isometric
differential at the center and therefore small local distance distortion.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Metric Set
open scoped ContDiff ENNReal Manifold Topology Bundle NNReal

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

/-- Read the surface embedding in fixed metric tangent spaces at its center. -/
def normalizedEmbedding (surface : EmbeddedSurface M S) (center : S)
    (vector : SurfaceTangent center) : SpatialTangent (surface.map center) :=
  RiemannianVolume.normalizedChart (I := 𝓡∂ 3) (surface.map center)
    (surface.map (RiemannianVolume.normalizedInverse (I := 𝓡 2) center vector))

theorem normalizedEmbedding_fderiv (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    fderiv ℝ (surface.normalizedEmbedding center)
      (RiemannianVolume.normalizedChart (I := 𝓡 2) center center) =
        surface.differential center := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let coordinateCenter := RiemannianVolume.normalizedChart (I := 𝓡 2) center center
  have hinverseValue : RiemannianVolume.normalizedInverse (I := 𝓡 2) center coordinateCenter =
      center := RiemannianVolume.normalizedInverse_chart center (mem_extChartAt_source center)
  have htarget : RiemannianVolume.chartLinearEquiv (I := 𝓡 2) center coordinateCenter ∈
      interior (extChartAt (𝓡 2) center).target := by
    simpa only [coordinateCenter, RiemannianVolume.normalizedChart,
      ContinuousLinearEquiv.apply_symm_apply] using
      (ModelWithCorners.isInteriorPoint_iff.mp
        (BoundarylessManifold.isInteriorPoint (I := 𝓡 2) (x := center)))
  have hinverse := RiemannianVolume.normalizedInverse_smoothAt center htarget
  have hsurface : ContMDiffAt (𝓡 2) (𝓡∂ 3) 1 surface.map center :=
    surface.smoothEmbedding.contMDiff.contMDiffAt.of_le (by simp)
  have hambient := RiemannianVolume.normalizedChart_smoothAt
    (I := 𝓡∂ 3) (surface.map center) (mem_extChartAt_source (surface.map center))
  have hcomposition :
      mfderiv (𝓡 2) 𝓘(ℝ, SpatialTangent (surface.map center))
        (RiemannianVolume.normalizedChart (I := 𝓡∂ 3) (surface.map center) ∘ surface.map) center =
      surface.differential center := by
    rw [mfderiv_comp center (hambient.mdifferentiableAt one_ne_zero)
      (hsurface.mdifferentiableAt one_ne_zero),
      RiemannianVolume.normalizedChart_mfderiv_self, ContinuousLinearMap.id_comp]
    rfl
  have hcompositeSmooth := hambient.comp center hsurface
  have houterSmooth : ContMDiffAt (𝓡 2) 𝓘(ℝ, SpatialTangent (surface.map center)) 1
      (RiemannianVolume.normalizedChart (I := 𝓡∂ 3) (surface.map center) ∘ surface.map)
      (RiemannianVolume.normalizedInverse (I := 𝓡 2) center coordinateCenter) := by
    simpa only [hinverseValue] using hcompositeSmooth
  have hchain := mfderiv_comp coordinateCenter (houterSmooth.mdifferentiableAt one_ne_zero)
    (hinverse.mdifferentiableAt one_ne_zero)
  have hinverseDerivative : mfderiv 𝓘(ℝ, SurfaceTangent center) (𝓡 2)
      (RiemannianVolume.normalizedInverse (I := 𝓡 2) center) coordinateCenter =
      ContinuousLinearMap.id ℝ (SurfaceTangent center) := by
    rw [RiemannianVolume.normalizedInverse_mfderiv center htarget, hinverseValue,
      ← RiemannianVolume.chartLinearEquiv_symm_coe center,
      ← RiemannianVolume.chartLinearEquiv_coe center]
    ext vector
    exact (RiemannianVolume.chartLinearEquiv (I := 𝓡 2) center).symm_apply_apply vector
  rw [hinverseValue, hcomposition, hinverseDerivative] at hchain
  have hchain' :
      fderiv ℝ (surface.normalizedEmbedding center) coordinateCenter =
        (surface.differential center).comp
          (ContinuousLinearMap.id ℝ (SurfaceTangent center)) := by
    simpa +instances only [normalizedEmbedding, mfderiv_eq_fderiv,
      ContinuousLinearMap.ext_iff, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
      NormedSpace.fromTangentSpace, tangentSpaceCastModel, Function.comp_def] using! hchain
  simpa only [ContinuousLinearMap.comp_id] using hchain'

theorem normalizedEmbedding_contDiffAt (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    ContDiffAt ℝ 1 (surface.normalizedEmbedding center)
      (RiemannianVolume.normalizedChart (I := 𝓡 2) center center) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let coordinateCenter := RiemannianVolume.normalizedChart (I := 𝓡 2) center center
  have hinverseValue : RiemannianVolume.normalizedInverse (I := 𝓡 2) center coordinateCenter =
      center := RiemannianVolume.normalizedInverse_chart center (mem_extChartAt_source center)
  have htarget : RiemannianVolume.chartLinearEquiv (I := 𝓡 2) center coordinateCenter ∈
      interior (extChartAt (𝓡 2) center).target := by
    simpa only [coordinateCenter, RiemannianVolume.normalizedChart,
      ContinuousLinearEquiv.apply_symm_apply] using
      (ModelWithCorners.isInteriorPoint_iff.mp
        (BoundarylessManifold.isInteriorPoint (I := 𝓡 2) (x := center)))
  have hinverse := RiemannianVolume.normalizedInverse_smoothAt center htarget
  have hsurface : ContMDiffAt (𝓡 2) (𝓡∂ 3) 1 surface.map
      (RiemannianVolume.normalizedInverse (I := 𝓡 2) center coordinateCenter) := by
    rw [hinverseValue]
    exact surface.smoothEmbedding.contMDiff.contMDiffAt.of_le (by simp)
  have hambient : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpatialTangent (surface.map center)) 1
      (RiemannianVolume.normalizedChart (I := 𝓡∂ 3) (surface.map center))
      (surface.map (RiemannianVolume.normalizedInverse (I := 𝓡 2) center coordinateCenter)) := by
    rw [hinverseValue]
    exact RiemannianVolume.normalizedChart_smoothAt _ (mem_extChartAt_source _)
  exact (hambient.comp coordinateCenter (hsurface.comp coordinateCenter hinverse)).contDiffAt

/-- The actual normalized surface map admits near-isometric two-point comparisons. -/
theorem normalizedEmbedding_near_isometry (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) {factor : ℝ≥0} (hfactor : 1 < factor) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    ∃ neighborhood ∈ 𝓝 (RiemannianVolume.normalizedChart (I := 𝓡 2) center center),
      ∀ first ∈ neighborhood, ∀ second ∈ neighborhood,
        ‖surface.normalizedEmbedding center first - surface.normalizedEmbedding center second‖ ≤
            factor * ‖first - second‖ ∧
          ‖first - second‖ ≤ factor *
            ‖surface.normalizedEmbedding center first - surface.normalizedEmbedding center second‖ := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (SurfaceTangent center) := by
    change FiniteDimensional ℝ SurfacePoint
    infer_instance
  have hstrict := (surface.normalizedEmbedding_contDiffAt data center).hasStrictFDerivAt_fderiv
    one_ne_zero
  rw [surface.normalizedEmbedding_fderiv data center] at hstrict
  obtain ⟨neighborhood, hneighborhood, -, hcomparison⟩ :=
    GeometricMeasure.exists_immersion_linear_comparison hstrict
      (surface.differential_injective center) hfactor
  refine ⟨neighborhood, hneighborhood, ?_⟩
  intro first hfirst second hsecond
  simpa only [← map_sub, surface.differential_norm data center] using
    hcomparison first hfirst second hsecond

end

end JSPPenrose.EmbeddedSurface
