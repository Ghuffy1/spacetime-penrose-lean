module

public import JSPPenrose.TranslatedEllipticWeakModel
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
The divergence forcing in the translated equation has a uniform L6
bound. Its spatial part is dominated by the original gradient and its
source-average part is dominated by the original scalar-source bound.
-/

@[expose] public section

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem translated_forcing_six_norm_le
    {region : Set (EuclideanSpace ℝ (Fin 3))} [IsFiniteMeasure (volume.restrict region)]
    (flux : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hflux : Measurable (Function.uncurry flux))
    (gradient : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hgradient : Measurable gradient) (hgradientSix : MemLp gradient 6 (volume.restrict region))
    (source : EuclideanSpace ℝ (Fin 3) → ℝ) (hsource : Measurable source)
    (sourceBound : ℝ) (hsourceBound : 0 ≤ sourceBound)
    (hsourcePointwise : ∀ point, |source point| ≤ sourceBound)
    (direction : Fin 3) (step : ℝ) (hstep : step ≠ 0)
    (spatialBound : ℝ)
    (hspatial : ∀ᵐ point ∂volume.restrict region,
      ‖flux (point + hshift direction step) (gradient point) - flux point (gradient point)‖ ≤
        spatialBound * |step| * ‖gradient point‖)
    (forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict region))
    (hforcing : MemLp forcing 6 (volume.restrict region))
    (hforcingAE : forcing =ᵐ[volume.restrict region] fun point =>
      -translatedSpatialError flux gradient (hshift direction step) step point -
        segmentSourceAverage source direction step point • EuclideanSpace.single direction (1:ℝ)) :
    (eLpNorm forcing 6 (volume.restrict region)).toReal ≤
      spatialBound * (eLpNorm gradient 6 (volume.restrict region)).toReal +
        (measureUnivNNReal (volume.restrict region) : ℝ) ^ (1 / 6 : ℝ) * sourceBound := by
  classical
  letI : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
  let error := translatedSpatialError flux gradient (hshift direction step) step
  have herror : MemLp error 6 (volume.restrict region) :=
    translatedSpatialError_memLp hflux hgradient hgradientSix (hshift direction step)
      step hstep spatialBound hspatial
  let average := fun point => segmentSourceAverage source direction step point •
    EuclideanSpace.single direction (1:ℝ)
  have haverage : MemLp average 6 (volume.restrict region) :=
    (segmentSourceAverage_memLp hsource hsourcePointwise direction step region 6).continuousLinearMap_comp (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single direction (1:ℝ)))
  let errorClass := herror.toLp error
  let gradientClass := hgradientSix.toLp gradient
  let averageClass := haverage.toLp average
  let forcingClass := hforcing.toLp forcing
  have herrorNorm : ‖errorClass‖ ≤ spatialBound * ‖gradientClass‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [herror.coeFn_toLp, hgradientSix.coeFn_toLp, hspatial]
      with point herrorPoint hgradientPoint hspatialPoint
    rw [herrorPoint, hgradientPoint]
    exact translatedSpatialError_norm_le flux gradient (hshift direction step) point
      step hstep spatialBound hspatialPoint
  have haverageNorm : ‖averageClass‖ ≤
      (measureUnivNNReal (volume.restrict region) : ℝ) ^ (1 / 6 : ℝ) * sourceBound := by
    have hbound : ‖averageClass‖ ≤
        (measureUnivNNReal (volume.restrict region) : ℝ) ^ ((6 : ℝ≥0∞).toReal⁻¹) * sourceBound := by
      apply Lp.norm_le_of_ae_bound hsourceBound
      filter_upwards [haverage.coeFn_toLp] with point hpoint
      rw [hpoint]
      change ‖segmentSourceAverage source direction step point • EuclideanSpace.single direction (1:ℝ)‖ ≤ _
      simpa only [norm_smul, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single,
        norm_one, mul_one] using segmentSourceAverage_abs_le hsourcePointwise direction step point
    simpa only [ENNReal.toReal_ofNat, one_div] using hbound
  have hclass : forcingClass = -errorClass - averageClass := by
    apply Lp.ext
    filter_upwards [hforcing.coeFn_toLp, hforcingAE, herror.coeFn_toLp,
      haverage.coeFn_toLp, Lp.coeFn_sub (-errorClass) averageClass,
      Lp.coeFn_neg errorClass] with point hforce hformula herr havg hsub hneg
    rw [hforce, hformula, hsub, Pi.sub_apply, hneg, Pi.neg_apply, herr, havg]
  calc
    (eLpNorm forcing 6 (volume.restrict region)).toReal = ‖forcingClass‖ :=
      (Lp.norm_toLp forcing hforcing).symm
    _ ≤ ‖errorClass‖ + ‖averageClass‖ := by
      rw [hclass]
      simpa only [norm_neg] using norm_sub_le (-errorClass) averageClass
    _ ≤ _ := add_le_add herrorNorm haverageNorm
    _ = _ := by rw [Lp.norm_toLp gradient hgradientSix]

end

end JSPPenrose.NonlinearEvans
