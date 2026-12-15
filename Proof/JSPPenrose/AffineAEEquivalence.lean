module

public import JSPPenrose.AffineMeasureScaling

/-!
Almost-everywhere statements on an affine image are equivalent to
their pullbacks. The positive Jacobian proves the reverse direction.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set

theorem ae_comp_positiveAffineEquiv_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (measure : Measure E) [Measure.IsAddHaarMeasure measure]
    (center : E) {scale : ℝ} (hscale : 0 < scale) (region : Set E) {property : E → Prop} :
    (∀ᵐ point ∂measure.restrict (positiveAffineEquiv center hscale '' region), property point) ↔
      ∀ᵐ point ∂measure.restrict region, property (positiveAffineEquiv center hscale point) := by
  constructor
  · exact ae_comp_positiveAffineEquiv measure center hscale region
  · intro hpullback
    have hmap := (positiveAffineEquiv center hscale).measurableEmbedding.ae_map_iff.mpr hpullback
    rw [map_restrict_positiveAffineEquiv] at hmap
    exact (Measure.ae_ennreal_smul_measure_iff (by positivity :
      ENNReal.ofReal ((scale ^ Module.finrank ℝ E)⁻¹) ≠ 0)).mp hmap

end

end JSPPenrose
