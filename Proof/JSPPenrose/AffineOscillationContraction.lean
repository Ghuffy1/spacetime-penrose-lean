module

public import JSPPenrose.ScaleUniformOscillation

/-!
Affine value normalization converts the scale-uniform reduction into
a contraction of an arbitrary almost-everywhere value interval. A
source term supplies the additive error in the contraction recurrence.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NonlinearEvans

theorem exists_affine_oscillation_contraction
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound) :
    ∃ contraction, 0 < contraction ∧ contraction < 1 ∧ ∃ sourceConstant > 0,
      ∀ (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ), 0 < radius →
        ∀ graph : H1amb (ball center radius), graph ∈ W12 (ball center radius) →
        ∀ (coefficient : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center radius))),
        (∀ᵐ point ∂volume.restrict (ball center radius), ∀ vector,
          ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) →
        (∀ᵐ point ∂volume.restrict (ball center radius), ‖coefficient point‖ ≤ coefficientBound) →
        (flux =ᵐ[volume.restrict (ball center radius)] fun point =>
          coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point) →
        (∀ test : H01 (ball center radius),
          inner ℝ flux (vectorOfClasses (fun index => (test : H1amb (ball center radius)) index.succ)) = 0) →
        MemLp forcing 6 (volume.restrict (ball center radius)) →
        ∀ lower upper : ℝ, lower ≤ upper →
        (∀ᵐ point ∂volume.restrict (ball center radius), lower ≤ graph 0 point ∧ graph 0 point ≤ upper) →
        ∃ newLower newUpper : ℝ, lower ≤ newLower ∧ newUpper ≤ upper ∧ newLower ≤ newUpper ∧
          (∀ᵐ point ∂volume.restrict (ball center (radius / 4)),
            newLower ≤ graph 0 point ∧ graph 0 point ≤ newUpper) ∧
          newUpper - newLower ≤ contraction * (upper - lower) +
            sourceConstant * radius ^ (1 / 2 : ℝ) *
              (eLpNorm forcing 6 (volume.restrict (ball center radius))).toReal := by
  obtain ⟨threshold, hthreshold, reduction, hreduction, hsmall, hreduce⟩ :=
    exists_scale_uniform_oscillation_reduction ellipticity coefficientBound hellipticity hcoefficientBound
  let contraction := 1 - reduction / 2
  let sourceConstant := 2 / threshold
  have hcontraction : 0 < contraction := by dsimp only [contraction]; linarith
  have hcontractionSmall : contraction < 1 := by dsimp only [contraction]; linarith
  have hsourceConstant : 0 < sourceConstant := by dsimp only [sourceConstant]; positivity
  refine ⟨contraction, hcontraction, hcontractionSmall, sourceConstant, hsourceConstant, ?_⟩
  intro center radius hradius graph hgraph coefficient flux forcing hcoercive hbound hflux hweak hforcing
    lower upper horder hrange
  let size := radius ^ (1 / 2 : ℝ) * (eLpNorm forcing 6 (volume.restrict (ball center radius))).toReal
  have hsize : 0 ≤ size := mul_nonneg (Real.rpow_nonneg hradius.le _) ENNReal.toReal_nonneg
  have hrangeInner := ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (by linarith : radius / 4 ≤ radius)) hrange
  by_cases hwidth : 0 < upper - lower
  · by_cases hlarge : 2 * size ≤ threshold * (upper - lower)
    · let scalar := 2 / (upper - lower)
      let midpoint := (upper + lower) / 2
      let normalized := affineGraph graph scalar (-scalar * midpoint)
      have hscalar : 0 < scalar := by dsimp only [scalar]; positivity
      have hnormalized := affineGraph_mem_W12 isOpen_ball hgraph scalar (-scalar * midpoint)
      have hnormalizedValue := affineGraph_zero_ae graph scalar (-scalar * midpoint)
      obtain ⟨hnormalizedFlux, hnormalizedWeak⟩ :=
        affine_graph_weak_equation graph coefficient flux forcing hflux hweak scalar (-scalar * midpoint)
      obtain ⟨hnormalizedForcing, hnormalizedNorm⟩ := scaled_forcing_six forcing hforcing scalar
      have hnormalizedSmall : radius ^ (1 / 2 : ℝ) *
          (eLpNorm (scalar • forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2
            (volume.restrict (ball center radius))) 6 (volume.restrict (ball center radius))).toReal ≤ threshold := by
        rw [hnormalizedNorm, abs_of_pos hscalar]
        change radius ^ (1 / 2 : ℝ) * ((2 / (upper - lower)) *
          (eLpNorm forcing 6 (volume.restrict (ball center radius))).toReal) ≤ threshold
        rw [show radius ^ (1 / 2 : ℝ) * ((2 / (upper - lower)) *
            (eLpNorm forcing 6 (volume.restrict (ball center radius))).toReal) =
            (2 * size) / (upper - lower) by dsimp only [size]; ring]
        exact (div_le_iff₀ hwidth).mpr hlarge
      have hnormalizedRange : ∀ᵐ point ∂volume.restrict (ball center radius), |normalized 0 point| ≤ 1 := by
        filter_upwards [hnormalizedValue, hrange] with point hvalue hpoint
        rw [hvalue]
        rw [abs_le]
        have hnormalizedValue : scalar * graph 0 point + -scalar * midpoint =
            (2 * graph 0 point - (upper + lower)) / (upper - lower) := by
          dsimp only [scalar, midpoint]
          ring
        rw [hnormalizedValue]
        constructor
        · exact (le_div_iff₀ hwidth).mpr (by nlinarith [hpoint.1])
        · exact (div_le_iff₀ hwidth).mpr (by nlinarith [hpoint.2])
      have hresult := hreduce center radius hradius normalized hnormalized coefficient
        (scalar • flux) (scalar • forcing) hcoercive hbound hnormalizedFlux hnormalizedWeak
        hnormalizedForcing hnormalizedSmall hnormalizedRange
      have hvalueInner := ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball (by linarith : radius / 4 ≤ radius)) hnormalizedValue
      rcases hresult with hupper | hlower
      · refine ⟨lower, upper - reduction * (upper - lower) / 2, le_rfl, ?_, ?_, ?_, ?_⟩
        · nlinarith
        · nlinarith
        · filter_upwards [hupper, hvalueInner, hrangeInner] with point hpoint hequal hrangeAt
          refine ⟨hrangeAt.1, ?_⟩
          rw [hequal] at hpoint
          have hformula : scalar * graph 0 point + -scalar * midpoint =
              (2 * graph 0 point - (upper + lower)) / (upper - lower) := by
            dsimp only [scalar, midpoint]
            ring
          rw [hformula] at hpoint
          have hmultiplied := (div_le_iff₀ hwidth).mp hpoint
          nlinarith
        · dsimp only [contraction, sourceConstant, size]
          nlinarith [mul_nonneg hsourceConstant.le hsize]
      · refine ⟨lower + reduction * (upper - lower) / 2, upper, ?_, le_rfl, ?_, ?_, ?_⟩
        · nlinarith
        · nlinarith
        · filter_upwards [hlower, hvalueInner, hrangeInner] with point hpoint hequal hrangeAt
          refine ⟨?_, hrangeAt.2⟩
          rw [hequal] at hpoint
          have hformula : scalar * graph 0 point + -scalar * midpoint =
              (2 * graph 0 point - (upper + lower)) / (upper - lower) := by
            dsimp only [scalar, midpoint]
            ring
          rw [hformula] at hpoint
          have hmultiplied := (le_div_iff₀ hwidth).mp hpoint
          nlinarith
        · dsimp only [contraction, sourceConstant, size]
          nlinarith [mul_nonneg hsourceConstant.le hsize]
    · refine ⟨lower, upper, le_rfl, le_rfl, horder, hrangeInner, ?_⟩
      have hsourceLarge : upper - lower ≤ sourceConstant * size := by
        dsimp only [sourceConstant]
        have hlarge' : threshold * (upper - lower) ≤ 2 * size := le_of_lt (lt_of_not_ge hlarge)
        calc
          upper - lower ≤ (2 * size) / threshold :=
            (le_div_iff₀ hthreshold).mpr (by nlinarith)
          _ = (2 / threshold) * size := by ring
      have hpositiveWidth : 0 ≤ contraction * (upper - lower) := mul_nonneg hcontraction.le hwidth.le
      rw [mul_assoc sourceConstant]
      change upper - lower ≤ contraction * (upper - lower) + sourceConstant * size
      linarith
  · have hwidthZero : upper - lower = 0 := le_antisymm (le_of_not_gt hwidth) (sub_nonneg.mpr horder)
    refine ⟨lower, upper, le_rfl, le_rfl, horder, hrangeInner, ?_⟩
    rw [mul_assoc sourceConstant]
    change upper - lower ≤ contraction * (upper - lower) + sourceConstant * size
    rw [hwidthZero, mul_zero, zero_add]
    exact mul_nonneg hsourceConstant.le hsize

end

end JSPPenrose.DeGiorgi
