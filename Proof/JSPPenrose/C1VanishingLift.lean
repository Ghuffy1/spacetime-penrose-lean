module

public import JSPPenrose.LiftedExhaustionC1

/-!
Subtracting a fixed C1 lift multiplied by a vanishing scale preserves
compact uniform convergence of values and first within derivatives.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Set
open scoped Topology ContDiff

theorem compact_C1_convergence_sub_vanishing_lift
    (region : Set SpatialPoint) (hcompact : IsCompact region) (hunique : UniqueDiffOn ℝ region)
    (raw corrected : ℕ → SpatialPoint → ℝ) (limit lift : SpatialPoint → ℝ)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop (𝓝 0))
    (hlift : ContDiffOn ℝ 1 lift region)
    (hraw : ∀ᶠ index in atTop, ContDiffOn ℝ 1 (raw index) region)
    (hrelation : ∀ᶠ index in atTop,
      EqOn (corrected index) (fun point => raw index point - scale index * lift point) region)
    (hvalues : TendstoUniformlyOn raw limit atTop region)
    (hderivatives : TendstoUniformlyOn (fun index => fderivWithin ℝ (raw index) region)
      (fderivWithin ℝ limit region) atTop region) :
    TendstoUniformlyOn corrected limit atTop region ∧
      TendstoUniformlyOn (fun index => fderivWithin ℝ (corrected index) region)
        (fderivWithin ℝ limit region) atTop region := by
  have hscaledValue := tendstoUniformlyOn_smul_zero_of_compact hcompact hlift.continuousOn hscale
  have hscaledDerivative := tendstoUniformlyOn_smul_zero_of_compact hcompact
    (hlift.continuousOn_fderivWithin hunique le_rfl) hscale
  have hvalueLimit : TendstoUniformlyOn
      (fun index point => raw index point - scale index * lift point) limit atTop region := by
    have h := hvalues.sub hscaledValue
    change TendstoUniformlyOn (fun index point => raw index point - scale index • lift point)
      (fun point => limit point - 0) atTop region at h
    simpa only [smul_eq_mul, sub_zero] using h
  have hderivativeLimit : TendstoUniformlyOn
      (fun index point => fderivWithin ℝ (raw index) region point -
        scale index • fderivWithin ℝ lift region point)
      (fderivWithin ℝ limit region) atTop region := by
    have h := hderivatives.sub hscaledDerivative
    change TendstoUniformlyOn
      (fun index point => fderivWithin ℝ (raw index) region point -
        scale index • fderivWithin ℝ lift region point)
      (fun point => fderivWithin ℝ limit region point - 0) atTop region at h
    simpa only [sub_zero] using h
  constructor
  · apply hvalueLimit.congr
    filter_upwards [hrelation] with index hindex point hpoint
    exact (hindex hpoint).symm
  · apply hderivativeLimit.congr
    filter_upwards [hrelation, hraw] with index hrelationIndex hrawIndex point hpoint
    have hsame := fderivWithin_congr' (𝕜 := ℝ) hrelationIndex hpoint
    have hsubtract := fderivWithin_fun_sub (hunique point hpoint)
      (hrawIndex.differentiableOn_one point hpoint)
      ((hlift.differentiableOn_one point hpoint).const_mul (scale index))
    have hscaleDerivative := fderivWithin_const_mul (hunique point hpoint)
      (hlift.differentiableOn_one point hpoint) (scale index)
    rw [hsubtract, hscaleDerivative] at hsame
    exact hsame.symm

end

end JSPPenrose
