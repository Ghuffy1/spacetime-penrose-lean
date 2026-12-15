module

public import JSPPenrose.DilatedEllipticEquation
public import JSPPenrose.AffineAEEquivalence
public import JSPPenrose.DeGiorgiSymmetricReduction

/-!
Scale-uniform oscillation reduction for measurable divergence-form
equations. Fixed unit-ball constants apply at every positive spatial
scale, with the correct square-root scaling of an L6 forcing.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NonlinearEvans

theorem exists_scale_uniform_oscillation_reduction
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound) :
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
          coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point) →
        (∀ test : H01 (ball center scale),
          inner ℝ flux (vectorOfClasses (fun index => (test : H1amb (ball center scale)) index.succ)) = 0) →
        MemLp forcing 6 (volume.restrict (ball center scale)) →
        scale ^ (1 / 2 : ℝ) * (eLpNorm forcing 6 (volume.restrict (ball center scale))).toReal ≤ sourceThreshold →
        (∀ᵐ point ∂volume.restrict (ball center scale), |graph 0 point| ≤ 1) →
        (∀ᵐ point ∂volume.restrict (ball center (scale / 4)), graph 0 point ≤ 1 - reduction) ∨
          (∀ᵐ point ∂volume.restrict (ball center (scale / 4)), -1 + reduction ≤ graph 0 point) := by
  obtain ⟨sourceThreshold, hsourceThreshold, reduction, hreduction, hsmall, hunit⟩ :=
    exists_symmetric_oscillation_reduction (0 : EuclideanSpace ℝ (Fin 3))
      (1 / 4) (1 / 2) (3 / 4) 1 ellipticity coefficientBound
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hellipticity hcoefficientBound
  refine ⟨sourceThreshold, hsourceThreshold, reduction, hreduction, hsmall, ?_⟩
  intro center scale hscale graph hgraph coefficient flux forcing hcoercive hbound hflux hweak
    hforcing hforcingSmall hvalue
  let transform := positiveAffineEquiv center hscale
  let region := ball (0 : EuclideanSpace ℝ (Fin 3)) 1
  have himage : positiveAffineEquiv center hscale '' region = ball center scale := by
    simpa only [mul_one] using positiveAffineEquiv_image_ball center hscale 1
  have hinnerImage : positiveAffineEquiv center hscale '' ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 4) =
      ball center (scale / 4) := by
    simpa only [mul_one_div] using positiveAffineEquiv_image_ball center hscale (1 / 4)
  have hrescale := exists_dilated_elliptic_equation center hscale region
  rw [himage] at hrescale
  obtain ⟨dilatedGraph, dilatedFlux, dilatedForcing, hdilatedGraph, hdilatedValue,
    hdilatedDerivative, hdilatedForcing, hdilatedCoercive, hdilatedBound, hdilatedFlux, hdilatedWeak⟩ :=
    hrescale graph hgraph coefficient flux forcing ellipticity coefficientBound hcoercive hbound hflux hweak
  have hforcingFormula := dilated_equation_source_six
    (V := EuclideanSpace ℝ (Fin 3)) center hscale region
  rw [himage] at hforcingFormula
  obtain ⟨hdilatedSix, hdilatedNorm⟩ := hforcingFormula forcing hforcing dilatedForcing hdilatedForcing
  have hdilatedSmall : (eLpNorm dilatedForcing 6 (volume.restrict region)).toReal ≤ sourceThreshold := by
    rw [hdilatedNorm]
    exact hforcingSmall
  have hpullback : ∀ᵐ point ∂volume.restrict region, |graph 0 (transform point)| ≤ 1 := by
    apply ae_comp_positiveAffineEquiv volume center hscale region
      (property := fun point => |graph 0 point| ≤ 1)
    simpa only [himage] using hvalue
  have hdilatedRange : ∀ᵐ point ∂volume.restrict region, |dilatedGraph 0 point| ≤ 1 := by
    filter_upwards [hdilatedValue, hpullback] with point hequal hpoint
    simpa only [hequal] using hpoint
  have hresult := hunit dilatedGraph hdilatedGraph (coefficient ∘ transform) dilatedFlux dilatedForcing
    hdilatedCoercive hdilatedBound hdilatedFlux hdilatedWeak hdilatedSix hdilatedSmall hdilatedRange
  have hvalueInner : (dilatedGraph 0 : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (ball 0 (1 / 4))] fun point => graph 0 (transform point) :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1)) hdilatedValue
  rcases hresult with hupper | hlower
  · left
    have hpreimage : ∀ᵐ point ∂volume.restrict (ball 0 (1 / 4)),
        graph 0 (transform point) ≤ 1 - reduction := by
      filter_upwards [hvalueInner, hupper] with point hequal hpoint
      rwa [hequal] at hpoint
    have htransferred := (ae_comp_positiveAffineEquiv_iff volume center hscale
      (ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 4))
      (property := fun point => graph 0 point ≤ 1 - reduction)).mpr hpreimage
    simpa only [hinnerImage] using htransferred
  · right
    have hpreimage : ∀ᵐ point ∂volume.restrict (ball 0 (1 / 4)),
        -1 + reduction ≤ graph 0 (transform point) := by
      filter_upwards [hvalueInner, hlower] with point hequal hpoint
      rwa [hequal] at hpoint
    have htransferred := (ae_comp_positiveAffineEquiv_iff volume center hscale
      (ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 4))
      (property := fun point => -1 + reduction ≤ graph 0 point)).mpr hpreimage
    simpa only [hinnerImage] using htransferred

end

end JSPPenrose.DeGiorgi
