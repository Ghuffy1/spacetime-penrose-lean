module

public import JSPPenrose.ContinuousIntrinsicMixedLoad
public import JSPPenrose.IntrinsicCompactMixedLoad
public import JSPPenrose.IntrinsicBoundaryTraceMap

/-! Compact continuous bulk and drift data, with an independent physical L2 boundary load. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance continuousCompactLoadMeasurableSpace : MeasurableSpace M := borel M
local instance continuousCompactLoadBorelSpace : BorelSpace M := ⟨rfl⟩

def compactContinuousMixedLoad (data : SmoothInitialData M) {domain : Set M}
    (hdomain : MeasurableSet domain) (hcompact : IsCompact (closure domain))
    (bulk : M → ℝ) (drift : SpatialVectorField M)
    (hbulk : ContinuousOn bulk (closure domain))
    (hdrift : ∀ point ∈ closure domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (drift other)) point) :
    ContinuousIntrinsicMixedLoad data domain := by
  have hnorm : ContinuousOn (fun point => data.tangentNorm point (drift point)) (closure domain) := by
    intro point hp
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
      ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
    exact ((hdrift point hp).inner_bundle (hdrift point hp)).continuousAt.sqrt.continuousWithinAt
  exact {
    bulk := domain.indicator bulk
    bulk_memLp := compact_indicator_memLp data hdomain hcompact bulk hbulk
    drift := drift
    drift_continuous := fun point hp => hdrift point (subset_closure hp)
    drift_memLp := compact_indicator_memLp data hdomain hcompact _ hnorm }

def continuousMixedBoundaryFunctional (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (load : ContinuousIntrinsicMixedLoad data domain)
    (boundarySource : Lp ℝ 2 (data.surfaceAreaMeasure.restrict ((𝓡∂ 3).boundary M))) :
    IntrinsicH1 data domain hcompact →L[ℝ] ℝ :=
  load.functional hcompact - IntrinsicH1.boundaryFunctional data endChart hcompact boundarySource

theorem compactContinuousMixedBoundaryFunctional_coe (data : SmoothInitialData M)
    (endChart : AsymptoticEnd M) {domain : Set M}
    (hdomain : MeasurableSet domain) (hcompact : IsCompact (closure domain))
    (bulk : M → ℝ) (drift : SpatialVectorField M)
    (hbulk : ContinuousOn bulk (closure domain))
    (hdrift : ∀ point ∈ closure domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (drift other)) point)
    (boundarySource : M → ℝ)
    (hboundary : MemLp boundarySource 2 (data.surfaceAreaMeasure.restrict ((𝓡∂ 3).boundary M)))
    (test : EnergyGenerator data domain hcompact) :
    continuousMixedBoundaryFunctional data endChart hcompact
      (compactContinuousMixedLoad data hdomain hcompact bulk drift hbulk hdrift)
      (hboundary.toLp boundarySource) test =
      (∫ point in domain, bulk point * (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) +
      (∫ point in domain, data.metric.inner point (drift point)
        (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume) -
      (∫ point in (𝓡∂ 3).boundary M, boundarySource point *
        (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.surfaceAreaMeasure) := by
  rw [continuousMixedBoundaryFunctional, ContinuousLinearMap.sub_apply,
    ContinuousIntrinsicMixedLoad.functional_coe, IntrinsicH1.boundaryFunctional_coe]
  change (∫ point, domain.indicator bulk point *
      (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) +
    (∫ point, data.metric.inner point (drift point)
      (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume) - _ = _
  have hbulkIntegral : (∫ point, domain.indicator bulk point *
      (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) =
      ∫ point in domain, bulk point *
        (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume := by
    rw [← integral_indicator hdomain]
    apply integral_congr_ae
    exact Eventually.of_forall fun point => by
      by_cases hp : point ∈ domain
      · simp only [indicator_of_mem hp]
      · simp only [indicator_of_notMem hp, zero_mul]
  have hdriftIntegral : (∫ point, data.metric.inner point (drift point)
      (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume) =
      ∫ point in domain, data.metric.inner point (drift point)
        (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro point hp
    have hgerm := generator_zero_near_artificial_boundary (EnergyGenerator.toSmooth data hcompact test) hp
    have hzero : data.gradient (EnergyGenerator.toSmooth data hcompact test) point = 0 := by
      rw [data.gradient_eq_of_eventuallyEq hgerm]
      letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      unfold SmoothInitialData.gradient
      simp only [mvfderiv_zero, map_zero]
    simp only [hzero, map_zero]
  rw [hbulkIntegral, hdriftIntegral]

end

end JSPPenrose.ManifoldMixedGraph
