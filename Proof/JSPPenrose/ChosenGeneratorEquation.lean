module

public import JSPPenrose.ContinuousIntrinsicCompactLoad

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.IntrinsicFixedProfileSecondMap
noncomputable section
open Bundle Filter Manifold MeasureTheory Set ManifoldMixedGraph
open scoped ContDiff Manifold Topology
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
theorem mixedBoundaryFunctional_coe_of_negative_loads (data : SmoothInitialData M)
    (endChart : AsymptoticEnd M) {domain : Set M}
    (hopen : IsOpen domain) (hcompact : IsCompact (closure domain))
    (load : ContinuousIntrinsicMixedLoad data domain) (bulk : M → ℝ)
    (drift : SpatialVectorField M) (boundary : M → ℝ)
    (hboundary : MemLp boundary 2 (data.surfaceAreaMeasure.restrict ((𝓡∂ 3).boundary M)))
    (hbulk : load.bulk = domain.indicator (fun point => -bulk point))
    (hdrift : load.drift = fun point => -drift point)
    (test : EnergyGenerator data domain hcompact) :
    continuousMixedBoundaryFunctional data endChart hcompact load (hboundary.toLp boundary) test =
      -(∫ point in domain, bulk point * (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) -
      (∫ point in domain, data.metric.inner point (drift point)
        (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume) -
      (∫ point in (𝓡∂ 3).boundary M, (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point *
        boundary point ∂data.surfaceAreaMeasure) := by
  rw [continuousMixedBoundaryFunctional, ContinuousLinearMap.sub_apply,
    ContinuousIntrinsicMixedLoad.functional_coe, IntrinsicH1.boundaryFunctional_coe]
  have hbulkIntegral : (∫ point, load.bulk point *
      (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) =
      -(∫ point in domain, bulk point * (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) := by
    rw [hbulk, ← integral_indicator hopen.measurableSet, ← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun point => by
      by_cases hp : point ∈ domain
      · simp only [indicator_of_mem hp, neg_mul]
      · simp only [indicator_of_notMem hp, zero_mul, neg_zero]
  have hdriftIntegral : (∫ point, load.driftDensity
      (EnergyGenerator.toSmooth data hcompact test) point ∂data.volume) =
      -(∫ point in domain, data.metric.inner point (drift point)
        (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume) := by
    simp only [ContinuousIntrinsicMixedLoad.driftDensity, hdrift, map_neg,
      ContinuousLinearMap.neg_apply, integral_neg]
    congr 1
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
  simp only [sub_eq_add_neg, neg_add, mul_comm]

end
end JSPPenrose.IntrinsicFixedProfileSecondMap

namespace JSPPenrose.ManifoldMixedGraph
noncomputable section
open Bundle Filter Manifold MeasureTheory Set IntrinsicFixedProfileSecondMap
open scoped ContDiff Manifold Topology
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
structure ProfileSecondChoice (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (domain : Set M) (hcompact : IsCompact (closure domain))
    (tensor : IntrinsicTensorField M) (weight source : M → ℝ)
    (drift : SpatialVectorField M) (boundary : M → ℝ) where
  coefficient : ContinuousIntrinsicWeightedCoefficient data domain
  coefficient_tensor : coefficient.tensor = tensor
  coefficient_weight : coefficient.weight = weight
  load : ContinuousIntrinsicMixedLoad data domain
  load_bulk : load.bulk = domain.indicator (fun point => -source point)
  load_drift : load.drift = fun point => -drift point
  boundary_memLp : MemLp boundary 2 (data.surfaceAreaMeasure.restrict ((𝓡∂ 3).boundary M))
  solution : IntrinsicH1 data domain hcompact
  equation : ∀ test, coefficient.form hcompact solution test =
    continuousMixedBoundaryFunctional data endChart hcompact load
      (boundary_memLp.toLp boundary) test
  unique : ∀ other, (∀ test, coefficient.form hcompact other test =
    continuousMixedBoundaryFunctional data endChart hcompact load
      (boundary_memLp.toLp boundary) test) → other = solution

theorem ProfileSecondChoice.original_equation
    {data : SmoothInitialData M} {endChart : AsymptoticEnd M}
    {domain : Set M} {hcompact : IsCompact (closure domain)}
    {tensor : IntrinsicTensorField M} {weight source : M → ℝ}
    {drift : SpatialVectorField M} {boundary : M → ℝ}
    (choice : ProfileSecondChoice data endChart domain hcompact tensor weight source drift boundary)
    (hopen : IsOpen domain) (test : EnergyGenerator data domain hcompact) :
    choice.coefficient.form hcompact choice.solution test =
      -(∫ point in domain, source point * (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) -
      (∫ point in domain, data.metric.inner point (drift point)
        (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume) -
      (∫ point in (𝓡∂ 3).boundary M, (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point *
        boundary point ∂data.surfaceAreaMeasure) :=
  (choice.equation test).trans (mixedBoundaryFunctional_coe_of_negative_loads data endChart
    hopen hcompact choice.load source drift boundary choice.boundary_memLp
    choice.load_bulk choice.load_drift test)

end
end JSPPenrose.ManifoldMixedGraph
