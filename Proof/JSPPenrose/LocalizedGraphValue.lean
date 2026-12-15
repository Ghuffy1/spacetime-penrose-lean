module

public import JSPPenrose.ArtificialSphereInnerGraph
public import EllipticPdes.Sobolev.Coefficients

/-! A localized coordinate graph retains the cutoff value on its whole coordinate region. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance localizedGraphValueMeasurableSpace : MeasurableSpace M := borel M
local instance localizedGraphValueBorelSpace : BorelSpace M := ⟨rfl⟩

theorem localized_graph_value_ae
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M) (region : Set SpatialPoint) (hregion : MeasurableSet region)
    (htarget : region ⊆ chart.chart.target)
    (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hsupport : HasCompactSupport cutoff) (hsource : tsupport cutoff ⊆ chart.chart.source)
    (hrange : ∀ point, cutoff point ∈ Icc (0 : ℝ) 1)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb region)
    (hgenerators : ∀ generator : EnergyGenerator data domain hcompact,
      localGraph generator = restrictAmbientH1 region
        (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource
          (EnergyGenerator.toSmooth data hcompact generator)))
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm region)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict region) ≤ measureBound • data.volume)
    (function : IntrinsicH1 data domain hcompact) :
    (localGraph function 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      fun point => cutoff (chart.chart.symm point) *
        IntrinsicH1.valueMap data hcompact function (chart.chart.symm point) := by
  let coordinateCutoff := zeroExtendedScalar chart cutoff
  have hcoordinateCutoff : ContDiff ℝ ∞ coordinateCutoff :=
    zeroExtendedScalar_contDiff chart cutoff hcutoff hsupport hsource
  have hcutoffBound : ∀ point, |coordinateCutoff point| ≤ 1 := by
    intro point
    by_cases hp : point ∈ chart.chart.target
    · rw [show coordinateCutoff point = cutoff (chart.chart.symm point) from
        zeroExtendedScalar_eq_on_target chart cutoff hp, abs_of_nonneg (hrange _).1]
      exact (hrange _).2
    · simp only [coordinateCutoff, zeroExtendedScalar, indicator_of_notMem hp, abs_zero, zero_le_one]
  let multiplier : L2D region →L[ℝ] L2D region :=
    mulCoeffL hcoordinateCutoff.continuous.measurable
      (Eventually.of_forall fun point => hcutoffBound point)
  let pullback := ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
  let weightedValue := multiplier.comp (pullback.comp (IntrinsicH1.valueMap data hcompact))
  let actualValue := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D region) 0).comp localGraph
  have hquasi : QuasiMeasurePreserving inverse (volume.restrict region) data.volume :=
    ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
  have hequal (value : IntrinsicH1 data domain hcompact) : actualValue value = weightedValue value := by
    refine UniformSpace.Completion.induction_on value
      (isClosed_eq actualValue.continuous weightedValue.continuous) ?_
    intro generator
    let scalar := EnergyGenerator.toSmooth data hcompact generator
    have hlocal := restrictAmbientH1_ae region hregion
      (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource scalar) 0
    have hraw : (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource scalar 0 : SpatialPoint → ℝ)
        =ᵐ[volume] zeroExtendedScalar chart (localizedScalar cutoff scalar) := by
      simpa only [Measure.restrict_univ] using
        interiorGeneratorGraph_value_ae chart cutoff hcutoff hsupport hsource scalar
    have hpull := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination
      (IntrinsicH1.valueMap data hcompact generator)
    have hscalar := hquasi.ae_eq_comp (EnergyGenerator.valueLp_ae data hcompact generator)
    rw [← IntrinsicH1.valueMap_coe] at hscalar
    have hmul := mulCoeffL_coeFn hcoordinateCutoff.continuous.measurable
      (Eventually.of_forall fun point => hcutoffBound point)
        (pullback (IntrinsicH1.valueMap data hcompact generator))
    apply Lp.ext
    filter_upwards [hlocal.trans (ae_restrict_of_ae hraw), hpull, hscalar, hmul,
      ae_restrict_mem hregion] with point hlocalAt hpullAt hscalarAt hmulAt hp
    change localGraph generator 0 point = multiplier (pullback (IntrinsicH1.valueMap data hcompact generator)) point
    rw [hgenerators, hlocalAt, zeroExtendedScalar_eq_on_target chart _ (htarget hp)]
    simp only [Function.comp_apply] at hscalarAt
    rw [hmulAt, hpullAt, hscalarAt, hinverseEq hp,
      show coordinateCutoff point = cutoff (chart.chart.symm point) from
        zeroExtendedScalar_eq_on_target chart cutoff (htarget hp)]
    rfl
  have hmul := mulCoeffL_coeFn hcoordinateCutoff.continuous.measurable
    (Eventually.of_forall fun point => hcutoffBound point)
      (pullback (IntrinsicH1.valueMap data hcompact function))
  have hpull := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination
    (IntrinsicH1.valueMap data hcompact function)
  have hactual : localGraph function 0 = weightedValue function := hequal function
  rw [hactual]
  filter_upwards [hmul, hpull, ae_restrict_mem hregion] with point hmulAt hpullAt hp
  change multiplier (pullback (IntrinsicH1.valueMap data hcompact function)) point = _
  rw [hmulAt, hpullAt, hinverseEq hp,
    show coordinateCutoff point = cutoff (chart.chart.symm point) from
      zeroExtendedScalar_eq_on_target chart cutoff (htarget hp)]

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
