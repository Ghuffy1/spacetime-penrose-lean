module

public import JSPPenrose.CompactInteriorGraph
public import JSPPenrose.MeasurableWeightedCoordinateEquation
public import JSPPenrose.ChosenGeneratorEquation
public import ProfileEstimates.HomotopyInteriorHeight

/-! Localization from the selected global mixed solution to every smooth interior chart.
Compact test supports supply a finite chart measure comparison; no global bound
on the chart domain is required. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.SmoothCoordinateChart
noncomputable section
open Bundle Filter Manifold MeasureTheory Metric Set ManifoldMixedGraph
open EllipticPdes.Sobolev EllipticPdes.Embedding
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance selectedInteriorMeasurableSpace : MeasurableSpace M := borel M
local instance selectedInteriorBorelSpace : BorelSpace M := ⟨rfl⟩

theorem weightedPrincipal_continuousOn_of_intrinsic (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {domain : Set M} (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    {V : Set SpatialPoint} (ht : V ⊆ chart.chart.target) (hm : MapsTo chart.chart.symm V domain) :
    ContinuousOn (chart.weightedPrincipal data coefficient.tensor coefficient.weight) V := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j x hx
  have htx := ht hx
  have hsrc := chart.chart.map_target htx
  have hpair := SmoothInitialData.tensorEvaluation_contMDiffAt_zero (coefficient.tensor_continuous _ (hm hx))
    ((chart.coordinateCovectorGradient_smoothAt data i hsrc).of_le (by simp))
    ((chart.coordinateCovectorGradient_smoothAt data j hsrc).of_le (by simp))
  have hinv := chart.chart.continuousAt_symm htx
  exact (((chart.volumeDensity_contDiffAt data htx).continuousAt.mul
    (continuousAt_const.mul ((coefficient.weight_continuous_at _ (hm hx)).comp hinv))).mul
    (hpair.continuousAt.comp hinv)).continuousWithinAt

theorem weightedDrift_component_continuousOn (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {domain : Set M} (field : SpatialVectorField M)
    (hfield : ∀ p ∈ domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0 (fun q => TotalSpace.mk' SpatialPoint q (field q)) p)
    {V : Set SpatialPoint} (ht : V ⊆ chart.chart.target) (hm : MapsTo chart.chart.symm V domain) (k : SpatialIndex) :
    ContinuousOn (fun y => chart.weightedDrift data field y k) V := by
  intro x hx
  have htx := ht hx
  have hpair := SmoothInitialData.tensorEvaluation_contMDiffAt_zero ((data.metric.contMDiff _).of_le (by simp))
    (hfield _ (hm hx)) ((chart.coordinateCovectorGradient_smoothAt data k (chart.chart.map_target htx)).of_le (by simp))
  exact ((chart.volumeDensity_contDiffAt data htx).continuousAt.mul
    (hpair.continuousAt.comp (chart.chart.continuousAt_symm htx))).continuousWithinAt

/-- On each relatively compact part of the chosen chart the one selected solution's graph
has the supplied value representative and satisfies the full original coordinate equation. -/
theorem selected_graph_and_interior_equation (c : SmoothCoordinateChart M) {data : SmoothInitialData M}
    {endChart : AsymptoticEnd M} {domain : Set M} {hcompact : IsCompact (closure domain)}
    {T : IntrinsicTensorField M} {W S : M → ℝ} {B : SpatialVectorField M} {N : M → ℝ}
    (choice : ProfileSecondChoice data endChart domain hcompact T W S B N)
    (ho : IsOpen domain) (hint : ∀ p ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint p)
    (Z : M → ℝ) (hZ : (IntrinsicH1.valueMap data hcompact choice.solution : M → ℝ) =ᵐ[data.volume.restrict domain] Z)
    {V K : Set SpatialPoint} (hV : IsOpen V) (hK : IsCompact K) (hKne : K.Nonempty)
    (hVK : V ⊆ K) (ht : K ⊆ c.chart.target) (hm : MapsTo c.chart.symm K domain) :
    ∃ g : H1amb V, g ∈ W12 V ∧ (g 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict V] Z ∘ c.chart.symm ∧
    ∀ ψ : SpatialPoint → ℝ, IsTestFn V ψ →
      (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∫ y in V,
        c.weightedPrincipal data T W y i j * g i.succ y * partialD j ψ y) +
      (∫ y in V, inner ℝ (c.weightedDrift data B y) (gradient ψ y)) =
      -(∫ y in V, c.weightedSource data S y * ψ y) := by
  obtain ⟨inv, hmeas, heq, C, _hC, hdom, graph, hW, _hclass, hvalue, hpartial⟩ :=
    c.exists_compact_interior_graph data hcompact hint hV hK hKne hVK ht
  have hquasi : QuasiMeasurePreserving inv (volume.restrict V) data.volume :=
    ⟨hmeas.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdom⟩
  have hreps : ∀ᵐ p ∂data.volume, p ∈ domain → (IntrinsicH1.valueMap data hcompact choice.solution : M → ℝ) p = Z p :=
    (ae_restrict_iff' ho.measurableSet).mp hZ
  refine ⟨graph choice.solution, hW _, ?_, ?_⟩
  · filter_upwards [hvalue choice.solution, hquasi.tendsto_ae.eventually hreps, ae_restrict_mem hV.measurableSet]
      with x h₁ h₂ hx
    rw [heq x hx] at h₂
    exact h₁.trans (h₂ (hm (hVK hx)))
  · intro ψ hψ
    have hsourceV : AEStronglyMeasurable (S ∘ c.chart.symm) (volume.restrict V) := by
      apply ((choice.load.bulk_memLp.aestronglyMeasurable.comp_quasiMeasurePreserving hquasi).neg).congr
      filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
      simp only [Pi.neg_apply, Function.comp_apply, heq x hx, choice.load_bulk,
        indicator_of_mem (hm (hVK hx)), neg_neg]
    have hfield (p) (hp : p ∈ domain) : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
        (fun q => TotalSpace.mk' SpatialPoint q (B q)) p := by
      have h := (choice.load.drift_continuous p hp).neg_section
      simpa only [choice.load_drift, Pi.neg_apply, neg_neg] using h
    have he := c.measurable_weighted_drift_coordinate_equation data ho hcompact hint choice.coefficient
      V K hV.measurableSet hK hVK ht (c.weightedPrincipal_continuousOn_of_intrinsic data choice.coefficient ht hm)
      graph hpartial S hsourceV B hfield N choice.solution
      (choice.original_equation ho) ψ hψ (by
        rintro _ ⟨x, hx, rfl⟩
        exact hm (hVK (hψ.2.2 hx)))
    simpa only [choice.coefficient_tensor, choice.coefficient_weight] using he

end
end JSPPenrose.SmoothCoordinateChart
