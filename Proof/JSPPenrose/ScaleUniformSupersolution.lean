module

public import JSPPenrose.SupersolutionDilation
public import JSPPenrose.AffinePhaseMass

/-! Common positive-phase constants for every spatial scale, with the retained L6 divergence source. -/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section
open TopologicalSpace
open scoped ENNReal NNReal
local instance phaseCoercionScaleUniformSupersolution {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} : CoeFun (EllipticPdes.testFunctions Ω) (fun _ => EuclideanSpace ℝ (Fin d) → ℝ) := ⟨fun t => t.val⟩

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem exists_scale_uniform_supersolution_expansion
    (ellipticity coefficientBound positiveMass : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hmass : 0 < positiveMass) :
    ∃ sourceThreshold > 0, ∃ reduction > 0, reduction < 1 ∧
      ∀ (center : EuclideanSpace ℝ (Fin 3)) (scale : ℝ), 0 < scale →
        ∀ graph : H1amb (ball center scale), graph ∈ W12 (ball center scale) →
        ∀ (coefficient : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
          (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center scale))),
        (∀ᵐ point ∂volume.restrict (ball center scale), ∀ vector,
          ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) →
        (∀ᵐ point ∂volume.restrict (ball center scale), ‖coefficient point‖ ≤ coefficientBound) →
        (flux =ᵐ[volume.restrict (ball center scale)] fun point =>
          coefficient point (vectorOfClasses (fun index => graph index.succ) point) + forcing point) →
        (∀ test : EllipticPdes.testFunctions (ball center scale), (∀ point, 0 ≤ test point) →
          0 ≤ ∫ point in ball center scale, inner ℝ (flux point)
            (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) →
        MemLp forcing 6 (volume.restrict (ball center scale)) →
        scale ^ (1 / 2 : ℝ) * (eLpNorm forcing 6 (volume.restrict (ball center scale))).toReal ≤ sourceThreshold →
        (∀ᵐ point ∂volume.restrict (ball center scale), 0 ≤ graph 0 point) →
        positiveMass * scale ^ (3 : ℕ) ≤
          (volume.restrict (ball center (scale / 2))).real {point | 1 ≤ graph 0 point} →
        ∀ᵐ point ∂volume.restrict (ball center (scale / 4)), reduction ≤ graph 0 point := by
  obtain ⟨sourceThreshold, hsourceThreshold, reduction, hreduction, hsmall, hunit⟩ :=
    exists_supersolution_expansion_with_forcing (0 : EuclideanSpace ℝ (Fin 3))
      (1 / 4) (1 / 2) (3 / 4) 1 ellipticity coefficientBound positiveMass
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hellipticity hcoefficientBound hmass
  refine ⟨sourceThreshold, hsourceThreshold, reduction, hreduction, hsmall, ?_⟩
  intro center scale hscale graph hgraph coefficient flux forcing hcoercive hbound hflux hweak
    hforcing hforcingSmall hnonnegative hpositive
  let transform := positiveAffineEquiv center hscale
  let region := ball (0 : EuclideanSpace ℝ (Fin 3)) 1
  have himage : positiveAffineEquiv center hscale '' region = ball center scale := by
    simpa only [mul_one] using positiveAffineEquiv_image_ball center hscale 1
  have hhalfImage : positiveAffineEquiv center hscale '' ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2) =
      ball center (scale / 2) := by
    simpa only [mul_one_div] using positiveAffineEquiv_image_ball center hscale (1 / 2)
  have hinnerImage : positiveAffineEquiv center hscale '' ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 4) =
      ball center (scale / 4) := by
    simpa only [mul_one_div] using positiveAffineEquiv_image_ball center hscale (1 / 4)
  have hrescale := exists_dilated_supersolution_data center hscale region
  rw [himage] at hrescale
  obtain ⟨dilatedGraph, dilatedFlux, dilatedForcing, hdilatedGraph, hdilatedValue,
    hdilatedForcing, hdilatedCoercive, hdilatedBound, hdilatedFlux, hdilatedWeak⟩ :=
    hrescale graph hgraph coefficient flux forcing ellipticity coefficientBound hcoercive hbound hflux hweak
  have hforcingFormula := six_norm_bound_after_dilation
    (V := EuclideanSpace ℝ (Fin 3)) center hscale region
  rw [himage] at hforcingFormula
  obtain ⟨hdilatedSix, hdilatedNorm⟩ := hforcingFormula forcing hforcing dilatedForcing hdilatedForcing
  have hdilatedSmall : (eLpNorm dilatedForcing 6 (volume.restrict region)).toReal ≤ sourceThreshold := by
    rw [hdilatedNorm]
    exact hforcingSmall
  have hnonnegativePullback : ∀ᵐ point ∂volume.restrict region, 0 ≤ graph 0 (transform point) := by
    apply ae_comp_positiveAffineEquiv volume center hscale region
      (property := fun point => 0 ≤ graph 0 point)
    simpa only [himage] using hnonnegative
  have hdilatedNonnegative : ∀ᵐ point ∂volume.restrict region, 0 ≤ dilatedGraph 0 point := by
    filter_upwards [hdilatedValue, hnonnegativePullback] with point hequal hpoint
    simpa only [hequal] using hpoint
  have hvalueHalf : (dilatedGraph 0 : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (ball 0 (1 / 2))] fun point => graph 0 (transform point) :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)) hdilatedValue
  have hphaseEquality :
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2))).real
          {point | 1 ≤ dilatedGraph 0 point} =
        (scale ^ (3 : ℕ))⁻¹ *
          (volume.restrict (ball center (scale / 2))).real {point | 1 ≤ graph 0 point} := by
    calc
      _ = (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2))).real
          {point | 1 ≤ graph 0 (transform point)} := by
        apply congrArg ENNReal.toReal
        apply measure_congr
        exact hvalueHalf.mono fun point hpoint => by simp only [mem_ofPred_eq, hpoint]
      _ = _ := by
        have h := phase_mass_positive_affine center hscale
          (ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)) {point | 1 ≤ graph 0 point}
        have heq : (positiveAffineEquiv center hscale) ⁻¹' {point | 1 ≤ graph 0 point} =
            {point | 1 ≤ graph 0 (transform point)} := by ext point; rfl
        rw [heq,hhalfImage] at h
        exact h
  have hdilatedPhase : positiveMass ≤
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2))).real
        {point | 1 ≤ dilatedGraph 0 point} := by
    rw [hphaseEquality]
    have hscaled := mul_le_mul_of_nonneg_left hpositive (inv_nonneg.mpr (pow_nonneg hscale.le 3))
    have hcancel : (scale ^ (3 : ℕ))⁻¹ * (positiveMass * scale ^ (3 : ℕ)) = positiveMass := by
      field_simp [hscale.ne']
    simpa only [hcancel] using hscaled
  have hresult := hunit dilatedGraph hdilatedGraph (coefficient ∘ transform) dilatedFlux dilatedForcing
    hdilatedCoercive hdilatedBound hdilatedFlux hdilatedWeak hdilatedSix hdilatedSmall
    hdilatedNonnegative hdilatedPhase
  have hvalueInner : (dilatedGraph 0 : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (ball 0 (1 / 4))] fun point => graph 0 (transform point) :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1)) hdilatedValue
  have hpreimage : ∀ᵐ point ∂volume.restrict (ball 0 (1 / 4)), reduction ≤ graph 0 (transform point) := by
    filter_upwards [hresult, hvalueInner] with point hpoint hequal
    rwa [hequal] at hpoint
  have htransferred := (ae_comp_positiveAffineEquiv_iff volume center hscale
    (ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 4))
    (property := fun point => reduction ≤ graph 0 point)).mpr hpreimage
  simpa only [hinnerImage] using htransferred

end

end JSPPenrose.DeGiorgi
