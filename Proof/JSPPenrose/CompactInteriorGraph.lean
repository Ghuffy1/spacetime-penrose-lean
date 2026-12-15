module

public import JSPPenrose.CompactInteriorGenerator

/-! Complete Sobolev pullback in any smooth interior chart, on any relatively compact open coordinate set. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
open JSPPenrose.NeumannReflection JSPPenrose.ManifoldMixedGraph
open EllipticPdes.Sobolev EllipticPdes.Embedding

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance conormalH1MeasurableSpace : MeasurableSpace M := borel M
local instance conormalH1BorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_compact_interior_graph (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (hint : ∀ p ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint p)
    {region compact : Set SpatialPoint} (hr : IsOpen region) (hc : IsCompact compact)
    (hne : compact.Nonempty) (hsub : region ⊆ compact) (ht : compact ⊆ chart.chart.target) :
    ∃ inverse : SpatialPoint → M, ∃ hinverse : Measurable inverse,
    (∀ y ∈ region, inverse y = chart.chart.symm y) ∧
    ∃ measureBound : ℝ≥0∞, ∃ hmeasureBound : measureBound ≠ ⊤,
    ∃ hdomination : Measure.map inverse (volume.restrict region) ≤ measureBound • data.volume,
    ∃ localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb region,
      (∀ u, localGraph u ∈ W12 region) ∧
      (∀ u, localGraph u 0 = ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
        (IntrinsicH1.valueMap data hcompact u)) ∧
      (∀ u, (localGraph u 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
        (IntrinsicH1.valueMap data hcompact u : M → ℝ) ∘ chart.chart.symm) ∧
      ∀ (generator : EnergyGenerator data domain hcompact) (direction : SpatialIndex),
        (localGraph (generator : IntrinsicH1 data domain hcompact) direction.succ : SpatialPoint → ℝ)
          =ᵐ[volume.restrict region]
            partialD direction ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘ chart.chart.symm) := by
  obtain ⟨inverse, hinverse, heq, measureBound, hmeasureBound, hm⟩ :=
    chart.exists_compact_inverse_domination data hint compact hc hne ht
  have hinverseEq (y) (hy : y ∈ region) := heq (ht (hsub hy))
  have hdomination := (Measure.map_mono (Measure.restrict_mono_set volume hsub) hinverse).trans hm
  refine ⟨inverse, hinverse, hinverseEq, measureBound, hmeasureBound, hdomination, ?_⟩
  obtain ⟨c, _, hc₀, _, hcomp⟩ := chart.exists_uniform_coordinate_H1_density_comparison data compact hc hne ht
  let bound := c * measureBound.toReal
  have hbound : 0 ≤ bound := mul_nonneg (zero_le_one.trans hc₀) ENNReal.toReal_nonneg
  have henergy (f : M → ℝ) (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) (hsupport : HasCompactSupport f) :
      (∫ y in region, f (chart.chart.symm y) ^ 2) +
      (∫ y in region, ‖gradient (f ∘ chart.chart.symm) y‖ ^ 2) ≤ bound * data.scalarH1Energy f := by
    have hreg (x) (hx : x ∈ compact) := chart.scalar_contDiffAt f hf (ht hx)
    have hval : ContinuousOn (fun y => f (chart.chart.symm y) ^ 2) compact :=
      fun x hx => ((hreg _ hx).continuousAt.pow 2).continuousWithinAt
    have hgrad : ContinuousOn (fun y => ‖gradient (f ∘ chart.chart.symm) y‖ ^ 2) compact := by
      intro x hx
      have hd := (hreg _ hx).continuousAt_fderiv (by simp)
      have hg : ContinuousAt (gradient (f ∘ chart.chart.symm)) x :=
        (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuousAt.comp hd
      exact (hg.norm.pow 2).continuousWithinAt
    rw [← integral_add ((hval.integrableOn_compact hc).mono_set hsub) ((hgrad.integrableOn_compact hc).mono_set hsub)]
    apply le_trans _ (chart.coordinate_H1_integral_le_of_inverse_measure_bound data compact hc ht
      inverse hinverse (fun x hx => heq (ht hx)) measureBound hmeasureBound hm c (zero_le_one.trans hc₀)
      f hf hsupport (fun x hx => (hcomp f hf x hx).1))
    exact integral_mono_measure (Measure.restrict_mono_set volume hsub)
      (Eventually.of_forall (coordinateH1Density_nonneg _))
      (((chart.coordinateH1Density_continuousOn f hf).mono ht).integrableOn_compact hc)
  let raw := chart.generatorGraph hr hc hsub ht domain
  let linear : EnergyGenerator data domain hcompact →ₗ[ℝ] H1amb region :=
    { toFun := fun generator => raw (EnergyGenerator.toSmooth data hcompact generator)
      map_add' := fun first second => raw.map_add _ _
      map_smul' := fun scalar generator => raw.map_smul scalar _ }
  have hlinearBound (generator : EnergyGenerator data domain hcompact) :
      ‖linear generator‖ ≤ Real.sqrt bound * ‖generator‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    change ‖raw (EnergyGenerator.toSmooth data hcompact generator)‖ ^ 2 ≤ _
    rw [mul_pow, Real.sq_sqrt hbound, EnergyGenerator.norm_sq,
      chart.generatorGraph_norm_sq hr hc hsub ht]
    exact henergy _ (EnergyGenerator.toSmooth data hcompact generator).property.1
      (generator_compact_support hcompact (EnergyGenerator.toSmooth data hcompact generator))
  let bounded := linear.mkContinuous (Real.sqrt bound) hlinearBound
  let localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb region := bounded.fromCompletion
  have hcoe (generator : EnergyGenerator data domain hcompact) :
      localGraph generator = raw (EnergyGenerator.toSmooth data hcompact generator) :=
    ContinuousLinearMap.fromCompletion_apply_coe bounded generator
  have hweak (value : IntrinsicH1 data domain hcompact) : localGraph value ∈ W12 region := by
    refine UniformSpace.Completion.induction_on value ?_ ?_
    · exact (Submodule.isClosed_orthogonal _).preimage localGraph.continuous
    · intro generator
      rw [hcoe]
      exact chart.generatorGraph_mem_W12 hr hc hsub ht _
  let valueMap := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D region) 0).comp localGraph
  let pulled := (ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination).comp
    (IntrinsicH1.valueMap data hcompact)
  have hvalue : valueMap = pulled := by
    apply ContinuousLinearMap.ext
    intro value
    refine UniformSpace.Completion.induction_on value ?_ ?_
    · exact isClosed_eq valueMap.continuous pulled.continuous
    · intro generator
      have hraw := chart.generatorGraph_value_ae hr hc hsub ht
        (EnergyGenerator.toSmooth data hcompact generator)
      have hpulled := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination
        (IntrinsicH1.valueMap data hcompact (generator : IntrinsicH1 data domain hcompact))
      rw [IntrinsicH1.valueMap_coe] at hpulled
      have hquasi : QuasiMeasurePreserving inverse (volume.restrict region) data.volume :=
        ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
      have hgenerator := hquasi.ae_eq_comp (EnergyGenerator.valueLp_ae data hcompact generator)
      apply Lp.ext
      filter_upwards [hraw, hpulled, hgenerator, ae_restrict_mem
        hr.measurableSet]
        with point hraw hpulled hgenerator hpoint
      change localGraph generator 0 point = _
      rw [hcoe, hraw]
      change (EnergyGenerator.toSmooth data hcompact generator : M → ℝ) (chart.chart.symm point) =
        ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
          (IntrinsicH1.valueMap data hcompact (generator : IntrinsicH1 data domain hcompact)) point
      rw [IntrinsicH1.valueMap_coe]
      simp only [Function.comp_apply] at hgenerator
      rw [hpulled, hgenerator, hinverseEq point hpoint]
  refine ⟨localGraph, hweak, ?_, ?_, ?_⟩
  · intro value
    exact congrArg (fun map : IntrinsicH1 data domain hcompact →L[ℝ] L2D region => map value) hvalue
  · intro value
    have hequal := congrArg (fun map : IntrinsicH1 data domain hcompact →L[ℝ] L2D region => map value) hvalue
    change localGraph value 0 = pulled value at hequal
    rw [hequal]
    have h := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination
      (IntrinsicH1.valueMap data hcompact value)
    apply h.trans
    filter_upwards [ae_restrict_mem
      hr.measurableSet] with point hpoint
    change IntrinsicH1.valueMap data hcompact value (inverse point) = _
    rw [hinverseEq point hpoint]
    rfl
  · intro generator direction
    rw [hcoe]
    exact chart.generatorGraph_partial_ae hr hc hsub ht _ direction

end
end JSPPenrose.SmoothCoordinateChart
