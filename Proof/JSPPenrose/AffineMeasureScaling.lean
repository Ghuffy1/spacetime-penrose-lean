module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
Exact pushforward and Lp laws for a positive affine dilation. These
identities provide the scale factors for measurable-coefficient local
elliptic estimates.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology Pointwise ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def positiveAffineEquiv (center : E) {scale : ℝ} (hscale : 0 < scale) : E ≃ᵐ E :=
  ((Homeomorph.smul (Units.mk0 scale hscale.ne')).trans (Homeomorph.addLeft center)).toMeasurableEquiv

theorem positiveAffineEquiv_apply (center : E) {scale : ℝ} (hscale : 0 < scale) (point : E) :
    positiveAffineEquiv center hscale point = center + scale • point := rfl

theorem map_positiveAffineEquiv (measure : Measure E) [Measure.IsAddHaarMeasure measure]
    (center : E) {scale : ℝ} (hscale : 0 < scale) :
    measure.map (positiveAffineEquiv center hscale) =
      ENNReal.ofReal ((scale ^ Module.finrank ℝ E)⁻¹) • measure := by
  have hmaps : measure.map (positiveAffineEquiv center hscale) =
      (measure.map (fun point : E => scale • point)).map (fun point => center + point) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    apply congrArg (fun mapping : E → E => measure.map mapping)
    funext point
    exact positiveAffineEquiv_apply center hscale point
  rw [hmaps, Measure.map_addHaar_smul measure hscale.ne', Measure.map_smul _ (by fun_prop),
    (measurePreserving_add_left measure center).map_eq,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hscale.le _))]

theorem positiveAffineEquiv_image_ball (center : E) {scale : ℝ}
    (hscale : 0 < scale) (radius : ℝ) :
    positiveAffineEquiv center hscale '' ball (0 : E) radius = ball center (scale * radius) := by
  change ((fun point : E => center + point) ∘ (fun point => scale • point)) '' ball 0 radius = _
  rw [image_comp, image_smul, _root_.smul_ball hscale.ne', smul_zero, Real.norm_of_nonneg hscale.le]
  change center +ᵥ ball (0 : E) (scale * radius) = _
  simpa only [vadd_eq_add, add_zero] using Metric.vadd_ball center (0 : E) (scale * radius)

theorem map_restrict_positiveAffineEquiv
    (measure : Measure E) [Measure.IsAddHaarMeasure measure]
    (center : E) {scale : ℝ} (hscale : 0 < scale) (region : Set E) :
    (measure.restrict region).map (positiveAffineEquiv center hscale) =
      ENNReal.ofReal ((scale ^ Module.finrank ℝ E)⁻¹) •
        measure.restrict (positiveAffineEquiv center hscale '' region) := by
  have hrestrict := (positiveAffineEquiv center hscale).restrict_map measure
    (positiveAffineEquiv center hscale '' region)
  rw [Set.preimage_image_eq _ (positiveAffineEquiv center hscale).injective] at hrestrict
  rw [← hrestrict, map_positiveAffineEquiv, Measure.restrict_smul]

theorem map_restrict_positiveAffineEquiv_ball
    (measure : Measure E) [Measure.IsAddHaarMeasure measure]
    (center : E) {scale : ℝ} (hscale : 0 < scale) (radius : ℝ) :
    (measure.restrict (ball (0 : E) radius)).map (positiveAffineEquiv center hscale) =
      ENNReal.ofReal ((scale ^ Module.finrank ℝ E)⁻¹) •
        measure.restrict (ball center (scale * radius)) := by
  rw [map_restrict_positiveAffineEquiv, positiveAffineEquiv_image_ball]

theorem memLp_comp_positiveAffineEquiv
    {F : Type*} [NormedAddCommGroup F]
    (measure : Measure E) [Measure.IsAddHaarMeasure measure]
    (center : E) {scale : ℝ} (hscale : 0 < scale)
    (region : Set E) {function : E → F} {exponent : ℝ≥0∞}
    (hfunction : MemLp function exponent
      (measure.restrict (positiveAffineEquiv center hscale '' region))) :
    MemLp (function ∘ positiveAffineEquiv center hscale) exponent (measure.restrict region) := by
  apply (positiveAffineEquiv center hscale).memLp_map_measure_iff.mp
  rw [map_restrict_positiveAffineEquiv]
  exact hfunction.smul_measure ENNReal.ofReal_ne_top

theorem ae_comp_positiveAffineEquiv
    (measure : Measure E) [Measure.IsAddHaarMeasure measure]
    (center : E) {scale : ℝ} (hscale : 0 < scale) (region : Set E) {property : E → Prop}
    (hproperty : ∀ᵐ point ∂measure.restrict (positiveAffineEquiv center hscale '' region), property point) :
    ∀ᵐ point ∂measure.restrict region, property (positiveAffineEquiv center hscale point) := by
  apply (positiveAffineEquiv center hscale).measurableEmbedding.ae_map_iff.mp
  rw [map_restrict_positiveAffineEquiv]
  exact Measure.ae_smul_measure hproperty _

theorem eLpNorm_comp_positiveAffineEquiv
    {F : Type*} [NormedAddCommGroup F]
    (measure : Measure E) [Measure.IsAddHaarMeasure measure]
    (center : E) {scale : ℝ} (hscale : 0 < scale) (region : Set E)
    (function : E → F) (exponent : ℝ≥0∞) (hexponent : exponent ≠ ∞)
    (hfunction : AEStronglyMeasurable function
      (measure.restrict (positiveAffineEquiv center hscale '' region))) :
    eLpNorm (function ∘ positiveAffineEquiv center hscale) exponent (measure.restrict region) =
      ENNReal.ofReal ((scale ^ Module.finrank ℝ E)⁻¹) ^ exponent.toReal⁻¹ *
        eLpNorm function exponent (measure.restrict (positiveAffineEquiv center hscale '' region)) := by
  rw [← (positiveAffineEquiv center hscale).measurableEmbedding.eLpNorm_map_measure,
    map_restrict_positiveAffineEquiv]
  simpa only [one_div, ENNReal.toReal_inv, smul_eq_mul] using
    eLpNorm_smul_measure_of_ne_top hexponent function
      (ENNReal.ofReal ((scale ^ Module.finrank ℝ E)⁻¹)) hfunction

end

end JSPPenrose
