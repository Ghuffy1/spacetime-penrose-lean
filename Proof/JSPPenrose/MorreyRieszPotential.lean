module

public import JSPPenrose.MorreyNewtonianPotential

/-! Local Riesz kernel bounds with an arbitrary singularity below the Morrey mass exponent. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal NNReal

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

theorem measure_zero_distance_eq_zero_of_morrey_mass
    (measure : Measure E) (center : E) (radius bound massExponent : ℝ)
    (hradius : 0 < radius) (hmassExponent : 0 < massExponent)
    (hmorrey : ∀ size : ℝ, 0 < size → size ≤ radius →
      measure (closedBall center size) ≤ ENNReal.ofReal (bound * size ^ massExponent)) :
    measure {point | dist center point = 0} = 0 := by
  have hscale : Tendsto (fun index : ℕ => radius * (1 / 2 : ℝ) ^ index) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul radius
  have hpower : Tendsto
      (fun index : ℕ => bound * (radius * (1 / 2 : ℝ) ^ index) ^ massExponent)
      atTop (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 massExponent
      (Or.inr hmassExponent.le)).tendsto.comp hscale).const_mul bound
    simpa only [Function.comp_apply, Real.zero_rpow hmassExponent.ne', mul_zero] using h
  have hlimit : Tendsto
      (fun index : ℕ => ENNReal.ofReal (bound * (radius * (1 / 2 : ℝ) ^ index) ^ massExponent))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hpower
  apply le_antisymm _ zero_le
  apply ge_of_tendsto' hlimit
  intro index
  have hsize : 0 < radius * (1 / 2 : ℝ) ^ index := by positivity
  have hsizeRadius : radius * (1 / 2 : ℝ) ^ index ≤ radius :=
    (mul_le_mul_of_nonneg_left
      (pow_le_one₀ (n := index) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)) hradius.le).trans_eq (mul_one radius)
  refine (measure_mono (fun point hpoint => ?_)).trans (hmorrey _ hsize hsizeRadius)
  rw [mem_closedBall, dist_comm, hpoint]
  exact hsize.le

private theorem riesz_kernel_le_dyadic_sum (center point : E) (radius singularity : ℝ)
    (hradius : 0 < radius) (hsingularity : 0 < singularity)
    (hpoint : point ∈ ball center radius) :
    ENNReal.ofReal ((dist center point) ^ (-singularity)) ≤
      ∑' index : ℕ, (closedBall center (radius * (1 / 2 : ℝ) ^ index)).indicator
        (fun _ => ENNReal.ofReal ((2 / (radius * (1 / 2 : ℝ) ^ index)) ^ singularity)) point := by
  by_cases hzero : dist center point = 0
  · rw [hzero, Real.zero_rpow (neg_ne_zero.mpr hsingularity.ne'), ENNReal.ofReal_zero]
    exact zero_le
  have hdistance : 0 < dist center point := lt_of_le_of_ne dist_nonneg (Ne.symm hzero)
  have hinside : dist center point < radius := by
    simpa only [mem_ball, dist_comm] using hpoint
  obtain ⟨index, hlower, hupper⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hdistance hradius) ((div_le_one hradius).mpr hinside.le)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hclosed : point ∈ closedBall center (radius * (1 / 2 : ℝ) ^ index) := by
    rw [mem_closedBall, dist_comm]
    simpa only [mul_comm] using (div_le_iff₀ hradius).mp hupper
  have hhalf : (radius * (1 / 2 : ℝ) ^ index) / 2 < dist center point := by
    have h := (lt_div_iff₀ hradius).mp hlower
    simp only [pow_succ] at h
    nlinarith only [h]
  have hdenominator : 0 < (radius * (1 / 2 : ℝ) ^ index) / 2 := by positivity
  have hinverse : (dist center point)⁻¹ ≤ 2 / (radius * (1 / 2 : ℝ) ^ index) := by
    have h := one_div_le_one_div_of_le hdenominator hhalf.le
    have hreciprocal : 1 / ((radius * (1 / 2 : ℝ) ^ index) / 2) =
        2 / (radius * (1 / 2 : ℝ) ^ index) := by field_simp
    simpa only [one_div] using h.trans_eq hreciprocal
  have hpower : (dist center point) ^ (-singularity) ≤
      (2 / (radius * (1 / 2 : ℝ) ^ index)) ^ singularity := by
    rw [Real.rpow_neg_eq_inv_rpow]
    exact Real.rpow_le_rpow (inv_nonneg.mpr dist_nonneg) hinverse hsingularity.le
  exact (ENNReal.ofReal_le_ofReal hpower).trans
    (by simpa only [indicator_of_mem hclosed] using
      (le_tsum (fun index : ℕ =>
        (closedBall center (radius * (1 / 2 : ℝ) ^ index)).indicator
          (fun _ => ENNReal.ofReal ((2 / (radius * (1 / 2 : ℝ) ^ index)) ^ singularity)) point) index))

theorem riesz_potential_le_of_morrey_closedBall
    (measure : Measure E) (center : E) (radius bound massExponent singularity : ℝ)
    (hradius : 0 < radius) (hbound : 0 ≤ bound) (hsingularity : 0 < singularity)
    (hgap : singularity < massExponent)
    (hmorrey : ∀ size : ℝ, 0 < size → size ≤ radius →
      measure (closedBall center size) ≤ ENNReal.ofReal (bound * size ^ massExponent)) :
    (∫⁻ point in ball center radius, ENNReal.ofReal ((dist center point) ^ (-singularity)) ∂measure) ≤
      ENNReal.ofReal (((2 : ℝ) ^ singularity * bound * radius ^ (massExponent - singularity)) /
        (1 - (1 / 2 : ℝ) ^ (massExponent - singularity))) := by
  let scale := fun index : ℕ => radius * (1 / 2 : ℝ) ^ index
  let shell := fun index : ℕ => (closedBall center (scale index)).indicator
    (fun _ => ENNReal.ofReal ((2 / scale index) ^ singularity))
  have hscale (index : ℕ) : 0 < scale index := by dsimp only [scale]; positivity
  have hscaleRadius (index : ℕ) : scale index ≤ radius := by
    exact (mul_le_mul_of_nonneg_left
      (pow_le_one₀ (n := index) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)) hradius.le).trans_eq (mul_one radius)
  have hshellMeasurable (index : ℕ) : Measurable (shell index) :=
    measurable_const.indicator measurableSet_closedBall
  have hpotential :
      (∫⁻ point in ball center radius, ENNReal.ofReal ((dist center point) ^ (-singularity)) ∂measure) ≤
        ∑' index : ℕ, ENNReal.ofReal ((2 / scale index) ^ singularity) *
          measure (closedBall center (scale index)) := by
    calc
      _ ≤ ∫⁻ point in ball center radius, ∑' index, shell index point ∂measure := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_ball] with point hpoint
        exact riesz_kernel_le_dyadic_sum center point radius singularity hradius hsingularity hpoint
      _ ≤ ∫⁻ point, ∑' index, shell index point ∂measure := setLIntegral_le_lintegral _ _
      _ = ∑' index : ℕ, ∫⁻ point, shell index point ∂measure :=
        lintegral_tsum (fun index => (hshellMeasurable index).aemeasurable)
      _ = _ := by
        congr 1
        funext index
        exact lintegral_indicator_const measurableSet_closedBall _
  have hcoefficient (index : ℕ) :
      (2 / scale index) ^ singularity * (bound * scale index ^ massExponent) =
        ((2 : ℝ) ^ singularity * bound * radius ^ (massExponent - singularity)) *
          ((1 / 2 : ℝ) ^ (massExponent - singularity)) ^ index := by
    have hsplit : scale index ^ massExponent =
        scale index ^ singularity * scale index ^ (massExponent - singularity) := by
      rw [← Real.rpow_add (hscale index)]
      congr 1
      ring
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) (hscale index).le, hsplit]
    have hcancel : (2 : ℝ) ^ singularity / scale index ^ singularity *
        (bound * (scale index ^ singularity * scale index ^ (massExponent - singularity))) =
        (2 : ℝ) ^ singularity * bound * scale index ^ (massExponent - singularity) := by
      field_simp [(Real.rpow_pos_of_pos (hscale index) singularity).ne']
      <;> ring
    rw [hcancel]
    dsimp only [scale]
    rw [Real.mul_rpow hradius.le (by positivity),
      ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  have hratioNonnegative : 0 ≤ (1 / 2 : ℝ) ^ (massExponent - singularity) :=
    Real.rpow_nonneg (by norm_num) _
  have hratioSmall : (1 / 2 : ℝ) ^ (massExponent - singularity) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hgap)
  have hseries := (summable_geometric_of_lt_one hratioNonnegative hratioSmall).mul_left
    ((2 : ℝ) ^ singularity * bound * radius ^ (massExponent - singularity))
  calc
    _ ≤ ∑' index : ℕ, ENNReal.ofReal ((2 / scale index) ^ singularity) *
        measure (closedBall center (scale index)) := hpotential
    _ ≤ ∑' index : ℕ, ENNReal.ofReal
        (((2 : ℝ) ^ singularity * bound * radius ^ (massExponent - singularity)) *
          ((1 / 2 : ℝ) ^ (massExponent - singularity)) ^ index) := by
      apply tsum_le_tsum
      intro index
      calc
        _ ≤ ENNReal.ofReal ((2 / scale index) ^ singularity) *
            ENNReal.ofReal (bound * scale index ^ massExponent) :=
          mul_le_mul_right (hmorrey _ (hscale index) (hscaleRadius index)) _
        _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) singularity), hcoefficient index]
    _ = ENNReal.ofReal (∑' index : ℕ,
        ((2 : ℝ) ^ singularity * bound * radius ^ (massExponent - singularity)) *
          ((1 / 2 : ℝ) ^ (massExponent - singularity)) ^ index) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun index => by positivity) hseries).symm
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hratioNonnegative hratioSmall]
      simp only [div_eq_mul_inv]

theorem riesz_potential_le_of_morrey_radius
    (measure : Measure E) (center : E) (commonRadius bound massExponent singularity : ℝ)
    (hcommonRadius : 0 < commonRadius) (hbound : 0 ≤ bound) (hsingularity : 0 < singularity)
    (hgap : singularity < massExponent)
    (hmorrey : ∀ size : ℝ, 0 < size → size ≤ commonRadius →
      measure (closedBall center size) ≤ ENNReal.ofReal (bound * size ^ massExponent))
    {radius : ℝ} (hradius : 0 < radius) (hsmall : radius ≤ commonRadius) :
    (∫⁻ point in ball center radius, ENNReal.ofReal ((dist center point) ^ (-singularity)) ∂measure) ≤
      ENNReal.ofReal (((2 : ℝ) ^ singularity * bound * radius ^ (massExponent - singularity)) /
        (1 - (1 / 2 : ℝ) ^ (massExponent - singularity))) :=
  riesz_potential_le_of_morrey_closedBall measure center radius bound massExponent singularity
    hradius hbound hsingularity hgap (fun size hsize hle => hmorrey size hsize (hle.trans hsmall))

theorem riesz_kernel_integrable_of_morrey
    (measure : Measure E) (center : E) (radius bound massExponent singularity : ℝ)
    (hradius : 0 < radius) (hbound : 0 ≤ bound) (hsingularity : 0 < singularity)
    (hgap : singularity < massExponent)
    (hmorrey : ∀ size : ℝ, 0 < size → size ≤ radius →
      measure (closedBall center size) ≤ ENNReal.ofReal (bound * size ^ massExponent)) :
    IntegrableOn (fun point => (dist center point) ^ (-singularity)) (ball center radius) measure := by
  have hmeasurable : Measurable (fun point : E => (dist center point) ^ (-singularity)) :=
    (continuous_const.dist continuous_id).measurable.pow measurable_const
  refine ⟨hmeasurable.aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun point => Real.rpow_nonneg dist_nonneg _)).mpr
  exact (riesz_potential_le_of_morrey_closedBall measure center radius bound massExponent singularity
    hradius hbound hsingularity hgap hmorrey).trans_lt ENNReal.ofReal_lt_top

theorem riesz_potential_le_of_morrey_ball
    (measure : Measure E) (center : E) (commonRadius bound massExponent singularity : ℝ)
    (hcommonRadius : 0 < commonRadius) (hbound : 0 ≤ bound) (hsingularity : 0 < singularity)
    (hgap : singularity < massExponent)
    (hmorrey : ∀ size : ℝ, 0 < size → size ≤ commonRadius →
      measure (ball center size) ≤ ENNReal.ofReal (bound * size ^ massExponent))
    {radius : ℝ} (hradius : 0 < radius) (hsmall : 2 * radius ≤ commonRadius) :
    (∫⁻ point in ball center radius, ENNReal.ofReal ((dist center point) ^ (-singularity)) ∂measure) ≤
      ENNReal.ofReal (((2 : ℝ) ^ singularity * (bound * (2 : ℝ) ^ massExponent) *
        radius ^ (massExponent - singularity)) /
        (1 - (1 / 2 : ℝ) ^ (massExponent - singularity))) := by
  apply riesz_potential_le_of_morrey_closedBall measure center radius
    (bound * (2 : ℝ) ^ massExponent) massExponent singularity hradius
    (mul_nonneg hbound (Real.rpow_nonneg (by norm_num) _)) hsingularity hgap
  intro size hsize hsizeRadius
  calc
    measure (closedBall center size) ≤ measure (ball center (2 * size)) :=
      measure_mono (closedBall_subset_ball (by linarith))
    _ ≤ ENNReal.ofReal (bound * (2 * size) ^ massExponent) :=
      hmorrey (2 * size) (by positivity) (by linarith)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hsize.le]
      congr 1
      ring

end

end JSPPenrose
