module

public import JSPPenrose.AffineAEEquivalence

/-! Real phase measures transform by the exact positive affine Jacobian. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open MeasureTheory Set
open scoped ENNReal

theorem phase_mass_positive_affine
    {dimension : ℕ} (center : EuclideanSpace ℝ (Fin dimension))
    {scale : ℝ} (hscale : 0 < scale) (region : Set (EuclideanSpace ℝ (Fin dimension)))
    (phase : Set (EuclideanSpace ℝ (Fin dimension))) :
    (volume.restrict region).real ((positiveAffineEquiv center hscale) ⁻¹' phase) =
      (scale ^ dimension)⁻¹ *
        (volume.restrict (positiveAffineEquiv center hscale '' region)).real phase := by
  have hmap := congrArg (fun measure : Measure (EuclideanSpace ℝ (Fin dimension)) => measure phase)
    (map_restrict_positiveAffineEquiv volume center hscale region)
  rw [MeasurableEquiv.map_apply, Measure.smul_apply, smul_eq_mul] at hmap
  have hreal := congrArg ENNReal.toReal hmap
  simpa only [measureReal_def, ENNReal.toReal_mul, finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hscale.le _))] using hreal

end

end JSPPenrose
