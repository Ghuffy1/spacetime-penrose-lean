module

public import JSPPenrose.CompactFlatHessianEstimate
public import JSPPenrose.CoordinateWeakSourceH1
public import EllipticPdes.Analysis.PoincareInequality
public import EllipticPdes.Regularity.Caccioppoli

/-! A local interpolation estimate from compactly supported integration by parts. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CutoffGradientInterpolation

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology
open EllipticPdes.Sobolev EllipticPdes.Regularity

private theorem integrable_product {first second : SpatialPoint → ℝ}
    (hfirst : ContDiff ℝ (⊤ : ℕ∞) first)
    (hsecond : ContDiff ℝ (⊤ : ℕ∞) second)
    (hsupport : HasCompactSupport second) :
    Integrable (fun point => first point * second point) :=
  (hfirst.continuous.mul hsecond.continuous).integrable_of_hasCompactSupport
    hsupport.mul_left

private theorem integral_partial_product {first second : SpatialPoint → ℝ}
    (hfirst : ContDiff ℝ (⊤ : ℕ∞) first)
    (hsecond : ContDiff ℝ (⊤ : ℕ∞) second)
    (hsupport : HasCompactSupport second) (index : SpatialIndex) :
    (∫ point, first point * partialD index second point) =
      -∫ point, partialD index first point * second point := by
  simpa only [partialD] using
    (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (integrable_product (contDiff_partialD hfirst index) hsecond hsupport)
      (integrable_product hfirst (contDiff_partialD hsecond index)
        (hasCompactSupport_partialD hsupport index))
      (integrable_product hfirst hsecond hsupport)
      (fun point _ => hfirst.differentiable (by simp) point)
      (fun point _ => hsecond.differentiable (by simp) point))

private theorem partial_product {first second : SpatialPoint → ℝ}
    (hfirst : ContDiff ℝ (⊤ : ℕ∞) first)
    (hsecond : ContDiff ℝ (⊤ : ℕ∞) second) (index : SpatialIndex) (point : SpatialPoint) :
    partialD index (fun other => first other * second other) point =
      first point * partialD index second point + second point * partialD index first point := by
  unfold partialD
  rw [fderiv_fun_mul (hfirst.differentiable (by simp) point)
    (hsecond.differentiable (by simp) point)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem cutoff_partial_energy_identity (function cutoff : SpatialPoint → ℝ)
    (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (hcutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff) (hcompact : HasCompactSupport cutoff)
    (index : SpatialIndex) :
    (∫ point, cutoff point ^ 2 * (partialD index function point) ^ 2) +
      2 * (∫ point, cutoff point * partialD index cutoff point *
        function point * partialD index function point) +
      (∫ point, cutoff point ^ 2 * function point *
        partialD index (partialD index function) point) = 0 := by
  let value := partialD index function
  have hvalue : ContDiff ℝ (⊤ : ℕ∞) value := contDiff_partialD hfunction index
  have hcutoffDerivative := contDiff_partialD hcutoff index
  have hsecond := contDiff_partialD hvalue index
  have henergy : Integrable (fun point => cutoff point ^ 2 * value point ^ 2) := by
    apply ((hcutoff.continuous.pow 2).mul (hvalue.continuous.pow 2)).integrable_of_hasCompactSupport
    simpa only [pow_two] using (hcompact.mul_right.mul_right :
      HasCompactSupport ((cutoff * cutoff) * (value * value)))
  have hcross : Integrable (fun point => cutoff point * partialD index cutoff point *
      function point * value point) :=
    (((hcutoff.continuous.mul hcutoffDerivative.continuous).mul hfunction.continuous).mul
      hvalue.continuous).integrable_of_hasCompactSupport
        (hcompact.mul_right.mul_right.mul_right)
  have hlast : Integrable (fun point => cutoff point ^ 2 * function point *
      partialD index value point) := by
    apply (((hcutoff.continuous.pow 2).mul hfunction.continuous).mul
      hsecond.continuous).integrable_of_hasCompactSupport
    simpa only [pow_two] using (hcompact.mul_right.mul_right.mul_right :
      HasCompactSupport (((cutoff * cutoff) * function) * partialD index value))
  have h := integral_partial_product (hcutoff.mul hvalue) (hcutoff.mul hfunction)
    hcompact.mul_right index
  have hleft : (∫ point, (cutoff * value) point * partialD index (cutoff * function) point) =
      (∫ point, cutoff point ^ 2 * value point ^ 2) +
        ∫ point, cutoff point * partialD index cutoff point * function point * value point := by
    rw [← integral_add henergy hcross]
    apply integral_congr_ae
    exact Eventually.of_forall fun point => by
      dsimp only
      rw [show partialD index (cutoff * function) point =
          cutoff point * partialD index function point + function point * partialD index cutoff point
        from partial_product hcutoff hfunction index point]
      change cutoff point * value point *
        (cutoff point * value point + function point * partialD index cutoff point) = _
      ring
  have hright : (∫ point, partialD index (cutoff * value) point * (cutoff * function) point) =
      (∫ point, cutoff point * partialD index cutoff point * function point * value point) +
        ∫ point, cutoff point ^ 2 * function point * partialD index value point := by
    rw [← integral_add hcross hlast]
    apply integral_congr_ae
    exact Eventually.of_forall fun point => by
      dsimp only
      rw [show partialD index (cutoff * value) point =
          cutoff point * partialD index value point + value point * partialD index cutoff point
        from partial_product hcutoff hvalue index point]
      change (cutoff point * partialD index value point + value point * partialD index cutoff point) *
        (cutoff point * function point) = _
      ring
  change (∫ point, (cutoff * value) point * partialD index (cutoff * function) point) =
    -(∫ point, partialD index (cutoff * value) point * (cutoff * function) point) at h
  rw [hleft, hright] at h
  change (∫ point, cutoff point ^ 2 * value point ^ 2) +
    2 * (∫ point, cutoff point * partialD index cutoff point * function point * value point) +
    (∫ point, cutoff point ^ 2 * function point * partialD index value point) = 0
  linarith

theorem cutoff_partial_energy_le (function cutoff : SpatialPoint → ℝ)
    (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (hcutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff) (hcompact : HasCompactSupport cutoff)
    (index : SpatialIndex) (amplitude : ℝ) (hamplitude : 0 ≤ amplitude)
    (hvalue : ∀ point ∈ tsupport cutoff, |function point| ≤ amplitude) :
    (∫ point, cutoff point ^ 2 * (partialD index function point) ^ 2) ≤
      4 * amplitude ^ 2 * (∫ point, (partialD index cutoff point) ^ 2) +
        2 * amplitude * (∫ point, cutoff point ^ 2 *
          |partialD index (partialD index function) point|) := by
  let value := partialD index function
  let second := partialD index value
  have hvalueSmooth : ContDiff ℝ (⊤ : ℕ∞) value := contDiff_partialD hfunction index
  have hsecondSmooth : ContDiff ℝ (⊤ : ℕ∞) second := contDiff_partialD hvalueSmooth index
  have hcutoffDerivative := contDiff_partialD hcutoff index
  have hcutoffDerivativeCompact := hasCompactSupport_partialD hcompact index
  have henergy : Integrable (fun point => cutoff point ^ 2 * value point ^ 2) := by
    apply ((hcutoff.continuous.pow 2).mul (hvalueSmooth.continuous.pow 2)).integrable_of_hasCompactSupport
    simpa only [pow_two] using (hcompact.mul_right.mul_right :
      HasCompactSupport ((cutoff * cutoff) * (value * value)))
  have hcross : Integrable (fun point => cutoff point * partialD index cutoff point *
      function point * value point) :=
    (((hcutoff.continuous.mul hcutoffDerivative.continuous).mul hfunction.continuous).mul
      hvalueSmooth.continuous).integrable_of_hasCompactSupport
        (hcompact.mul_right.mul_right.mul_right)
  have hlast : Integrable (fun point => cutoff point ^ 2 * function point * second point) := by
    apply (((hcutoff.continuous.pow 2).mul hfunction.continuous).mul
      hsecondSmooth.continuous).integrable_of_hasCompactSupport
    simpa only [pow_two] using (hcompact.mul_right.mul_right.mul_right :
      HasCompactSupport (((cutoff * cutoff) * function) * second))
  have hcutoffEnergy : Integrable (fun point => (partialD index cutoff point) ^ 2) := by
    apply (hcutoffDerivative.continuous.pow 2).integrable_of_hasCompactSupport
    simpa only [pow_two] using (hcutoffDerivativeCompact.mul_right :
      HasCompactSupport (partialD index cutoff * partialD index cutoff))
  have hsecondL1 : Integrable (fun point => cutoff point ^ 2 * |second point|) := by
    apply ((hcutoff.continuous.pow 2).mul hsecondSmooth.continuous.abs).integrable_of_hasCompactSupport
    simpa only [pow_two] using (hcompact.mul_right.mul_right :
      HasCompactSupport ((cutoff * cutoff) * fun point => |second point|))
  have hpointwise (point : SpatialPoint) :
      -(2 * (cutoff point * partialD index cutoff point * function point * value point)) -
        cutoff point ^ 2 * function point * second point ≤
      (1 / 2 : ℝ) * (cutoff point ^ 2 * value point ^ 2) +
        2 * amplitude ^ 2 * (partialD index cutoff point) ^ 2 +
        amplitude * (cutoff point ^ 2 * |second point|) := by
    by_cases hpoint : point ∈ tsupport cutoff
    · have hsquare : function point ^ 2 ≤ amplitude ^ 2 := by
        simpa only [sq_abs] using
          (sq_le_sq₀ (abs_nonneg (function point)) hamplitude).mpr (hvalue point hpoint)
      have hproduct := mul_le_mul_of_nonneg_left hsquare (sq_nonneg (partialD index cutoff point))
      have hlastPoint : -(function point * second point) ≤ amplitude * |second point| :=
        (neg_le_abs (function point * second point)).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hvalue point hpoint) (abs_nonneg _))
      have hweighted := mul_le_mul_of_nonneg_left hlastPoint (sq_nonneg (cutoff point))
      nlinarith [sq_nonneg (cutoff point * value point +
        2 * partialD index cutoff point * function point)]
    · have hzero := image_eq_zero_of_notMem_tsupport hpoint
      simp only [hzero, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, neg_zero,
        zero_sub, zero_add, add_zero]
      positivity
  have hintegral := integral_mono
    (((hcross.const_mul 2).neg).sub hlast)
    (((henergy.const_mul (1 / 2 : ℝ)).add (hcutoffEnergy.const_mul (2 * amplitude ^ 2))).add
      (hsecondL1.const_mul amplitude)) hpointwise
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hintegral
  have hleftIntegral :
      (∫ point, -(2 * (cutoff point * partialD index cutoff point * function point * value point)) -
        cutoff point ^ 2 * function point * second point) =
      -(2 * (∫ point, cutoff point * partialD index cutoff point * function point * value point)) -
        (∫ point, cutoff point ^ 2 * function point * second point) := by
    rw [integral_sub
      (f := fun point => -(2 * (cutoff point * partialD index cutoff point * function point * value point)))
      (g := fun point => cutoff point ^ 2 * function point * second point)
      (hcross.const_mul 2).neg hlast, integral_neg, integral_const_mul]
  have hrightIntegral :
      (∫ point, (1 / 2 : ℝ) * (cutoff point ^ 2 * value point ^ 2) +
        2 * amplitude ^ 2 * (partialD index cutoff point) ^ 2 +
        amplitude * (cutoff point ^ 2 * |second point|)) =
      (1 / 2 : ℝ) * (∫ point, cutoff point ^ 2 * value point ^ 2) +
        2 * amplitude ^ 2 * (∫ point, (partialD index cutoff point) ^ 2) +
        amplitude * (∫ point, cutoff point ^ 2 * |second point|) := by
    rw [integral_add
      (f := fun point => (1 / 2 : ℝ) * (cutoff point ^ 2 * value point ^ 2) +
        2 * amplitude ^ 2 * (partialD index cutoff point) ^ 2)
      (g := fun point => amplitude * (cutoff point ^ 2 * |second point|))
      ((henergy.const_mul (1 / 2 : ℝ)).add (hcutoffEnergy.const_mul (2 * amplitude ^ 2)))
      (hsecondL1.const_mul amplitude),
      integral_add
        (f := fun point => (1 / 2 : ℝ) * (cutoff point ^ 2 * value point ^ 2))
        (g := fun point => 2 * amplitude ^ 2 * (partialD index cutoff point) ^ 2)
        (henergy.const_mul (1 / 2 : ℝ)) (hcutoffEnergy.const_mul (2 * amplitude ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hleftIntegral, hrightIntegral] at hintegral
  have hidentity := cutoff_partial_energy_identity function cutoff hfunction hcutoff hcompact index
  change (∫ point, cutoff point ^ 2 * value point ^ 2) ≤
    4 * amplitude ^ 2 * (∫ point, (partialD index cutoff point) ^ 2) +
      2 * amplitude * (∫ point, cutoff point ^ 2 * |second point|)
  change (∫ point, cutoff point ^ 2 * value point ^ 2) +
    2 * (∫ point, cutoff point * partialD index cutoff point * function point * value point) +
    (∫ point, cutoff point ^ 2 * function point * second point) = 0 at hidentity
  linarith

theorem cutoff_second_partial_L1_le (function cutoff : SpatialPoint → ℝ)
    (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (hcutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff) (hcompact : HasCompactSupport cutoff)
    (index : SpatialIndex) (hessianBound : ℝ)
    (hhessian : (∫ point in tsupport cutoff,
      (partialD index (partialD index function) point) ^ 2) ≤ hessianBound) :
    (∫ point, cutoff point ^ 2 * |partialD index (partialD index function) point|) ≤
      Real.sqrt ((∫ point, cutoff point ^ 4) * hessianBound) := by
  let second := partialD index (partialD index function)
  have hsecondSmooth := contDiff_partialD (contDiff_partialD hfunction index) index
  have hcutoffMem : MemLp (fun point => cutoff point ^ 2) 2
      (volume.restrict (tsupport cutoff)) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact (isClosed_tsupport cutoff).measurableSet
      hcompact Subset.rfl (hcutoff.continuous.pow 2).continuousOn 2
  have hsecondMem : MemLp (fun point => |second point|) 2
      (volume.restrict (tsupport cutoff)) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact (isClosed_tsupport cutoff).measurableSet
      hcompact Subset.rfl hsecondSmooth.continuous.abs.continuousOn 2
  have hsquare := EllipticPdes.Analysis.sq_integral_mul_le hcutoffMem hsecondMem
  have hproductIntegral : (∫ point in tsupport cutoff, cutoff point ^ 2 * |second point|) =
      ∫ point, cutoff point ^ 2 * |second point| := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro point hpoint
    rw [image_eq_zero_of_notMem_tsupport hpoint, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have hfourthIntegral : (∫ point in tsupport cutoff, (cutoff point ^ 2) ^ 2) =
      ∫ point, cutoff point ^ 4 := by
    calc
      _ = ∫ point in tsupport cutoff, cutoff point ^ 4 := by
        congr 1
        funext point
        ring
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hpoint
        rw [image_eq_zero_of_notMem_tsupport hpoint, zero_pow (by decide : 4 ≠ 0)]
  rw [hproductIntegral, hfourthIntegral] at hsquare
  simp only [sq_abs] at hsquare
  have hfourthNonnegative : 0 ≤ ∫ point, cutoff point ^ 4 :=
    integral_nonneg fun point => by positivity
  exact Real.le_sqrt_of_sq_le (hsquare.trans
    (mul_le_mul_of_nonneg_left hhessian hfourthNonnegative))

theorem cutoff_partial_energy_le_hessian (function cutoff : SpatialPoint → ℝ)
    (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (hcutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff) (hcompact : HasCompactSupport cutoff)
    (index : SpatialIndex) (amplitude hessianBound : ℝ) (hamplitude : 0 ≤ amplitude)
    (hvalue : ∀ point ∈ tsupport cutoff, |function point| ≤ amplitude)
    (hhessian : (∫ point in tsupport cutoff,
      (partialD index (partialD index function) point) ^ 2) ≤ hessianBound) :
    (∫ point, cutoff point ^ 2 * (partialD index function point) ^ 2) ≤
      4 * amplitude ^ 2 * (∫ point, (partialD index cutoff point) ^ 2) +
        2 * amplitude * Real.sqrt ((∫ point, cutoff point ^ 4) * hessianBound) :=
  (cutoff_partial_energy_le function cutoff hfunction hcutoff hcompact index amplitude hamplitude hvalue).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (cutoff_second_partial_L1_le function cutoff hfunction hcutoff hcompact index hessianBound hhessian)
      (by positivity : 0 ≤ 2 * amplitude)))

theorem partial_energy_le_on_one_region (function cutoff : SpatialPoint → ℝ)
    (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (hcutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff) (hcompact : HasCompactSupport cutoff)
    (region : Set SpatialPoint) (hregion : MeasurableSet region)
    (hone : ∀ point ∈ region, cutoff point = 1)
    (index : SpatialIndex) (amplitude hessianBound : ℝ) (hamplitude : 0 ≤ amplitude)
    (hvalue : ∀ point ∈ tsupport cutoff, |function point| ≤ amplitude)
    (hhessian : (∫ point in tsupport cutoff,
      (partialD index (partialD index function) point) ^ 2) ≤ hessianBound) :
    (∫ point in region, (partialD index function point) ^ 2) ≤
      4 * amplitude ^ 2 * (∫ point, (partialD index cutoff point) ^ 2) +
        2 * amplitude * Real.sqrt ((∫ point, cutoff point ^ 4) * hessianBound) := by
  have henergy : Integrable (fun point => cutoff point ^ 2 *
      (partialD index function point) ^ 2) := by
    apply ((hcutoff.continuous.pow 2).mul
      ((contDiff_partialD hfunction index).continuous.pow 2)).integrable_of_hasCompactSupport
    simpa only [pow_two, Pi.mul_apply] using (hcompact.mul_right.mul_right :
      HasCompactSupport ((cutoff * cutoff) * (partialD index function * partialD index function)))
  calc
    _ = ∫ point in region, cutoff point ^ 2 * (partialD index function point) ^ 2 := by
      apply setIntegral_congr_fun hregion
      intro point hpoint
      change (partialD index function point) ^ 2 =
        cutoff point ^ 2 * (partialD index function point) ^ 2
      rw [hone point hpoint, one_pow, one_mul]
    _ ≤ ∫ point, cutoff point ^ 2 * (partialD index function point) ^ 2 :=
      setIntegral_le_integral henergy (Eventually.of_forall fun point =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ ≤ _ := cutoff_partial_energy_le_hessian function cutoff hfunction hcutoff hcompact
      index amplitude hessianBound hamplitude hvalue hhessian

end

end JSPPenrose.CutoffGradientInterpolation
