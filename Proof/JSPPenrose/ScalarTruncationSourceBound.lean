module

public import JSPPenrose.CompactLpSmallSets
public import EllipticPdes.Existence.DivFormMaximumTransport

/-!
An L2 source bounded by a scalar gradient magnitude is controlled when
paired with a positive-part truncation. Only the active superlevel set
where the original gradient is nonzero contributes to the pairing.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace JSPPenrose.ScalarTruncationSourceBound

variable {X : Type*} [MeasurableSpace X] {measure : Measure X}

theorem inner_source_truncation_le
    (value gradient source truncatedValue truncatedGradient : Lp ℝ 2 measure)
    (level bound : ℝ) (hbound : 0 ≤ bound)
    (hsource : ∀ᵐ point ∂measure, |source point| ≤ bound * gradient point)
    (hvalue : (truncatedValue : X → ℝ) =ᵐ[measure] fun point => max (value point - level) 0)
    (hgradient : (truncatedGradient : X → ℝ) =ᵐ[measure] fun point =>
      if level < value point then gradient point else 0) :
    inner ℝ source truncatedValue ≤ bound * ‖truncatedGradient‖ *
      (eLpNorm (truncatedValue : X → ℝ) 2
        (measure.restrict (EllipticPdes.truncSupport value gradient level))).toReal := by
  let active := EllipticPdes.truncSupport (value : X → ℝ) (gradient : X → ℝ) level
  have hactive : MeasurableSet active := EllipticPdes.measurableSet_truncSupport
    (Lp.stronglyMeasurable value).measurable (Lp.stronglyMeasurable gradient).measurable level
  have hlocalized : MemLp (active.indicator (truncatedValue : X → ℝ)) 2 measure :=
    (Lp.memLp truncatedValue).indicator hactive.nullMeasurableSet
  let localized := hlocalized.toLp (active.indicator (truncatedValue : X → ℝ))
  have hpointwise : ∀ᵐ point ∂measure,
      inner ℝ (source point) (truncatedValue point) ≤
        bound * inner ℝ (truncatedGradient point) (localized point) := by
    filter_upwards [hsource, hvalue, hgradient, hlocalized.coeFn_toLp]
      with point hsourceAt hvalueAt hgradientAt hlocalAt
    have hproduct : source point * truncatedValue point ≤
        bound * (truncatedGradient point * localized point) := by
      rw [hlocalAt]
      by_cases hlevel : level < value point
      · rw [hgradientAt, if_pos hlevel]
        by_cases hnonzero : gradient point ≠ 0
        · have hmember : point ∈ active := ⟨hlevel, hnonzero⟩
          rw [indicator_of_mem hmember]
          have hsourceUpper := (le_abs_self (source point)).trans hsourceAt
          have hnonnegative : 0 ≤ truncatedValue point := by
            rw [hvalueAt]
            exact le_max_right _ _
          exact (mul_le_mul_of_nonneg_right hsourceUpper hnonnegative).trans_eq (by ring)
        · have hzero : gradient point = 0 := not_ne_iff.mp hnonzero
          have hsourceZero : source point = 0 := by
            apply abs_eq_zero.mp
            rw [hzero, mul_zero] at hsourceAt
            exact le_antisymm hsourceAt (abs_nonneg _)
          rw [hsourceZero, hzero, zero_mul, zero_mul, mul_zero]
      · have hvalueZero : truncatedValue point = 0 := by
          rw [hvalueAt, max_eq_right (sub_nonpos.mpr (le_of_not_gt hlevel))]
        rw [hvalueZero, hgradientAt, if_neg hlevel, mul_zero, zero_mul, mul_zero]
    simpa only [Real.inner_apply, mul_comm, mul_left_comm, mul_assoc] using hproduct
  have hinner : inner ℝ source truncatedValue ≤ bound * inner ℝ truncatedGradient localized := by
    rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
    exact integral_mono_ae (L2.integrable_inner source truncatedValue)
      ((L2.integrable_inner truncatedGradient localized).const_mul bound) hpointwise
  have hnorm : ‖localized‖ =
      (eLpNorm (truncatedValue : X → ℝ) 2 (measure.restrict active)).toReal := by
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hactive.nullMeasurableSet]
  calc
    inner ℝ source truncatedValue ≤ bound * inner ℝ truncatedGradient localized := hinner
    _ ≤ bound * (‖truncatedGradient‖ * ‖localized‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hbound
    _ = _ := by rw [hnorm]; ring

end JSPPenrose.ScalarTruncationSourceBound
