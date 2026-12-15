module

public import JSPPenrose.IntrinsicMixedLoad
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
Compactness supplies the L2 inputs of the intrinsic mixed load. The scalar
input represents div(C), while the tangent inputs are the conormal lift C
and the frozen drift B. Their load is (div(C)-E)v + g(C-B,grad v).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance compactLoadMeasurableSpace : MeasurableSpace M := borel M
local instance compactLoadBorelSpace : BorelSpace M := ⟨rfl⟩

theorem compact_indicator_memLp (data : SmoothInitialData M) {domain : Set M}
    (hdomain : MeasurableSet domain) (hcompact : IsCompact (closure domain))
    (function : M → ℝ) (hfunction : ContinuousOn function (closure domain)) :
    MemLp (domain.indicator function) 2 data.volume := by
  letI : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  letI : IsFiniteMeasure (data.volume.restrict domain) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hcompact.measure_lt_top⟩
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hfunction
  have hmem : MemLp function 2 (data.volume.restrict domain) :=
    MemLp.of_bound ((hfunction.mono subset_closure).aestronglyMeasurable hdomain) bound
      ((ae_restrict_mem hdomain).mono fun point hp => hbound point (subset_closure hp))
  exact (memLp_indicator_iff_restrict hdomain.nullMeasurableSet).mpr hmem

def compactMixedLoad (data : SmoothInitialData M) {domain : Set M}
    (hdomain : MeasurableSet domain) (hcompact : IsCompact (closure domain))
    (bulk divergenceLift : M → ℝ) (lift drift : SpatialVectorField M)
    (hbulk : ContinuousOn bulk (closure domain))
    (hdivergence : ContinuousOn divergenceLift (closure domain))
    (hlift : ∀ point ∈ closure domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (lift other)) point)
    (hdrift : ∀ point ∈ closure domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (drift other)) point) :
    IntrinsicMixedLoad data domain := by
  let difference : SpatialVectorField M := fun point => lift point - drift point
  have hsmooth : ∀ point ∈ closure domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (difference other)) point :=
    fun point hp => (hlift point hp).sub_section (hdrift point hp)
  have hnorm : ContinuousOn (fun point => data.tangentNorm point (difference point)) (closure domain) := by
    intro point hp
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
      ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
    have hsquare : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
        (fun other => data.metric.inner other (difference other) (difference other)) point :=
      (hsmooth point hp).inner_bundle (hsmooth point hp)
    exact hsquare.continuousAt.sqrt.continuousWithinAt
  exact {
    bulk := domain.indicator (fun point => divergenceLift point - bulk point)
    bulk_memLp := compact_indicator_memLp data hdomain hcompact _ (hdivergence.sub hbulk)
    drift := difference
    drift_smooth := fun point hp => hsmooth point (subset_closure hp)
    drift_memLp := compact_indicator_memLp data hdomain hcompact _ hnorm }

theorem compactMixedLoad_functional_coe (data : SmoothInitialData M) {domain : Set M}
    (hdomain : MeasurableSet domain) (hcompact : IsCompact (closure domain))
    (bulk divergenceLift : M → ℝ) (lift drift : SpatialVectorField M)
    (hbulk : ContinuousOn bulk (closure domain))
    (hdivergence : ContinuousOn divergenceLift (closure domain))
    (hlift : ∀ point ∈ closure domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (lift other)) point)
    (hdrift : ∀ point ∈ closure domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (drift other)) point)
    (test : EnergyGenerator data domain hcompact) :
    (compactMixedLoad data hdomain hcompact bulk divergenceLift lift drift hbulk hdivergence hlift hdrift).functional
      hcompact (test : IntrinsicH1 data domain hcompact) =
      (∫ point in domain, (divergenceLift point - bulk point) *
        (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) +
      (∫ point in domain, data.metric.inner point (lift point - drift point)
        (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume) := by
  rw [IntrinsicMixedLoad.functional_coe]
  change (∫ point, domain.indicator (fun other => divergenceLift other - bulk other) point *
      (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) +
    (∫ point, data.metric.inner point (lift point - drift point)
      (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume) = _
  congr 1
  · rw [← integral_indicator hdomain]
    apply integral_congr_ae
    exact Eventually.of_forall fun point => by
      by_cases hp : point ∈ domain
      · simp only [indicator_of_mem hp]
      · simp only [indicator_of_notMem hp, zero_mul]
  · symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro point hp
    have hgerm := generator_zero_near_artificial_boundary
      (EnergyGenerator.toSmooth data hcompact test) hp
    have hzero : data.gradient (EnergyGenerator.toSmooth data hcompact test) point = 0 := by
      rw [data.gradient_eq_of_eventuallyEq hgerm]
      letI : RiemannianBundle (SpatialTangent : M → Type _) :=
        ⟨data.metric.toRiemannianMetric⟩
      unfold SmoothInitialData.gradient
      simp only [mvfderiv_zero, map_zero]
    simp only [hzero, map_zero]

end

end JSPPenrose.ManifoldMixedGraph
