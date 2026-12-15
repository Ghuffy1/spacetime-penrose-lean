module

public import JSPPenrose.WeightedScalarComposition

/-!
Joint L2 continuity of a bounded continuous scalar multiplier and its
L2 weight. The varying-weight contribution is bounded by the scalar
supremum. The remaining contribution uses the fixed-weight convergence
proved in WeightedScalarComposition.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace JSPPenrose.BoundedScalarLpMultiplier

variable {X : Type*} [MeasurableSpace X] {measure : Measure X}

theorem multiply_memLp
    (scalar : ℝ → ℝ) (hcontinuous : Continuous scalar)
    (bound : ℝ) (hbound : ∀ value, |scalar value| ≤ bound)
    (value weight : Lp ℝ 2 measure) :
    MemLp (fun point => scalar (value point) * weight point) 2 measure := by
  have htop : MemLp (fun point => scalar (value point)) ⊤ measure :=
    memLp_top_of_bound
      (hcontinuous.comp_aestronglyMeasurable (Lp.memLp value).aestronglyMeasurable)
      bound (Eventually.of_forall fun point => by
        simpa only [Real.norm_eq_abs] using hbound (value point))
  exact htop.mul (Lp.memLp weight)

def multiply
    (scalar : ℝ → ℝ) (hcontinuous : Continuous scalar)
    (bound : ℝ) (hbound : ∀ value, |scalar value| ≤ bound)
    (value weight : Lp ℝ 2 measure) : Lp ℝ 2 measure :=
  (multiply_memLp scalar hcontinuous bound hbound value weight).toLp
    (fun point => scalar (value point) * weight point)

theorem multiply_ae
    (scalar : ℝ → ℝ) (hcontinuous : Continuous scalar)
    (bound : ℝ) (hbound : ∀ value, |scalar value| ≤ bound)
    (value weight : Lp ℝ 2 measure) :
    (multiply scalar hcontinuous bound hbound value weight : X → ℝ)
      =ᵐ[measure] fun point => scalar (value point) * weight point :=
  (multiply_memLp scalar hcontinuous bound hbound value weight).coeFn_toLp

theorem multiply_norm_le
    (scalar : ℝ → ℝ) (hcontinuous : Continuous scalar)
    (bound : ℝ) (hbound : ∀ value, |scalar value| ≤ bound)
    (value weight : Lp ℝ 2 measure) :
    ‖multiply scalar hcontinuous bound hbound value weight‖ ≤ bound * ‖weight‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiply_ae scalar hcontinuous bound hbound value weight]
    with point hpoint
  rw [hpoint, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hbound _) (abs_nonneg _)

theorem multiply_sub_split
    (scalar : ℝ → ℝ) (hcontinuous : Continuous scalar)
    (bound : ℝ) (hbound : ∀ value, |scalar value| ≤ bound)
    (firstValue secondValue firstWeight secondWeight : Lp ℝ 2 measure) :
    multiply scalar hcontinuous bound hbound firstValue firstWeight -
        multiply scalar hcontinuous bound hbound secondValue secondWeight =
      multiply scalar hcontinuous bound hbound firstValue (firstWeight - secondWeight) +
        WeightedScalarComposition.weightedDifference scalar hcontinuous bound hbound
          secondWeight firstValue secondValue := by
  apply Lp.ext
  filter_upwards [multiply_ae scalar hcontinuous bound hbound firstValue firstWeight,
    multiply_ae scalar hcontinuous bound hbound secondValue secondWeight,
    multiply_ae scalar hcontinuous bound hbound firstValue (firstWeight - secondWeight),
    WeightedScalarComposition.weightedDifference_ae scalar hcontinuous bound hbound
      secondWeight firstValue secondValue,
    Lp.coeFn_sub
      (multiply scalar hcontinuous bound hbound firstValue firstWeight)
      (multiply scalar hcontinuous bound hbound secondValue secondWeight),
    Lp.coeFn_add
      (multiply scalar hcontinuous bound hbound firstValue (firstWeight - secondWeight))
      (WeightedScalarComposition.weightedDifference scalar hcontinuous bound hbound
        secondWeight firstValue secondValue),
    Lp.coeFn_sub firstWeight secondWeight]
    with point hfirst hsecond hdiff hweighted hsub hadd hweights
  rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hfirst, hsecond, hdiff, hweighted,
    hweights, Pi.sub_apply]
  ring

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 800000 in
theorem multiply_norm_sub_le
    (scalar : ℝ → ℝ) (hcontinuous : Continuous scalar)
    (bound : ℝ) (hbound : ∀ value, |scalar value| ≤ bound)
    (firstValue secondValue firstWeight secondWeight : Lp ℝ 2 measure) :
    ‖multiply scalar hcontinuous bound hbound firstValue firstWeight -
        multiply scalar hcontinuous bound hbound secondValue secondWeight‖ ≤
      bound * ‖firstWeight - secondWeight‖ +
        ‖WeightedScalarComposition.weightedDifference scalar hcontinuous bound hbound
          secondWeight firstValue secondValue‖ := by
  calc
    _ ≤ ‖multiply scalar hcontinuous bound hbound firstValue (firstWeight - secondWeight)‖ +
        ‖WeightedScalarComposition.weightedDifference scalar hcontinuous bound hbound
          secondWeight firstValue secondValue‖ := by
      rw [multiply_sub_split]
      exact norm_add_le _ _
    _ ≤ _ := add_le_add
      (multiply_norm_le scalar hcontinuous bound hbound firstValue (firstWeight - secondWeight))
      le_rfl

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 800000 in
theorem continuous_multiply
    (scalar : ℝ → ℝ) (hcontinuous : Continuous scalar)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value, |scalar value| ≤ bound) :
    Continuous (fun pair : Lp ℝ 2 measure × Lp ℝ 2 measure =>
      multiply scalar hcontinuous bound hbound pair.1 pair.2) := by
  refine continuous_iff_continuousAt.mpr (fun pair => ?_)
  have hconstant : Tendsto (fun _ : Lp ℝ 2 measure × Lp ℝ 2 measure => pair.2)
      (𝓝 pair) (𝓝 pair.2) := tendsto_const_nhds
  have hweightDifference : Tendsto
      (fun other : Lp ℝ 2 measure × Lp ℝ 2 measure => other.2 - pair.2)
      (𝓝 pair) (𝓝 (0 : Lp ℝ 2 measure)) := by
    have hsub : Tendsto
        (fun other : Lp ℝ 2 measure × Lp ℝ 2 measure => other.2 - pair.2)
        (𝓝 pair) (𝓝 (pair.2 - pair.2)) :=
      (continuous_snd.tendsto pair).sub hconstant
    simpa only [sub_self] using hsub
  have hweight : Tendsto (fun other : Lp ℝ 2 measure × Lp ℝ 2 measure =>
      bound * ‖other.2 - pair.2‖) (𝓝 pair) (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero, mul_zero] using hweightDifference.norm.const_mul bound
  have hzero : WeightedScalarComposition.weightedDifference scalar hcontinuous bound hbound
      pair.2 pair.1 pair.1 = 0 := by
    apply Lp.ext
    filter_upwards [WeightedScalarComposition.weightedDifference_ae scalar hcontinuous
      bound hbound pair.2 pair.1 pair.1, Lp.coeFn_zero ℝ 2 measure]
      with point hpoint hzero
    rw [hpoint, hzero, Pi.zero_apply, sub_self, zero_mul]
  have hscalarBase : Tendsto
      (fun value : Lp ℝ 2 measure =>
        WeightedScalarComposition.weightedDifference scalar hcontinuous bound hbound
          pair.2 value pair.1)
      (𝓝 pair.1) (𝓝 (0 : Lp ℝ 2 measure)) := by
    simpa only [hzero] using
      (WeightedScalarComposition.weightedDifference_continuous scalar hcontinuous
        bound hboundNonnegative hbound pair.2 pair.1).tendsto
  have hscalar : Tendsto (fun other : Lp ℝ 2 measure × Lp ℝ 2 measure =>
      WeightedScalarComposition.weightedDifference scalar hcontinuous bound hbound
        pair.2 other.1 pair.1) (𝓝 pair) (𝓝 (0 : Lp ℝ 2 measure)) :=
    hscalarBase.comp (continuous_fst.tendsto pair)
  have hscalarNorm : Tendsto (fun other : Lp ℝ 2 measure × Lp ℝ 2 measure =>
      ‖WeightedScalarComposition.weightedDifference scalar hcontinuous bound hbound
        pair.2 other.1 pair.1‖) (𝓝 pair) (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using hscalar.norm
  have hboundLimit : Tendsto (fun other : Lp ℝ 2 measure × Lp ℝ 2 measure =>
      bound * ‖other.2 - pair.2‖ +
        ‖WeightedScalarComposition.weightedDifference scalar hcontinuous bound hbound
          pair.2 other.1 pair.1‖) (𝓝 pair) (𝓝 (0 : ℝ)) := by
    simpa only [add_zero] using hweight.add hscalarNorm
  have hnorm : Tendsto (fun other : Lp ℝ 2 measure × Lp ℝ 2 measure =>
      ‖multiply scalar hcontinuous bound hbound other.1 other.2 -
        multiply scalar hcontinuous bound hbound pair.1 pair.2‖)
      (𝓝 pair) (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun _ => norm_nonneg _)
      (fun other => multiply_norm_sub_le scalar hcontinuous bound hbound
        other.1 pair.1 other.2 pair.2) hboundLimit
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

end JSPPenrose.BoundedScalarLpMultiplier
