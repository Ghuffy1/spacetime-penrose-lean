module

public import WeakPenrose.CoupledProfileHeight

@[expose] public section

noncomputable section

namespace JSPPenrose.ClosedFloorEstimates

open CoupledWarp

def profileRootDenominator (scale height slopeSq : ℝ) : ℝ :=
  Real.sqrt (1 + profileLapse scale height ^ 2 * slopeSq)

def profileCapillarySlope (scale height slopeSq : ℝ) : ℝ :=
  profileLapse scale height * slopeSq / profileRootDenominator scale height slopeSq

private theorem one_le_profileRootDenominator (scale height : ℝ) {slopeSq : ℝ}
    (hslope : 0 ≤ slopeSq) : 1 ≤ profileRootDenominator scale height slopeSq := by
  calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hslope))

theorem profileRootDenominator_eq_exp {scale height value slopeSq : ℝ} (hslope : 0 ≤ slopeSq)
    (hequation : heightResidual (profileLapse scale) slopeSq height = value) :
    profileRootDenominator scale height slopeSq = Real.exp (4 * (value - height)) := by
  let root := profileRootDenominator scale height slopeSq
  have hpositive : 0 < root := zero_lt_one.trans_le (one_le_profileRootDenominator scale height hslope)
  have hsquare : root ^ 2 = 1 + profileLapse scale height ^ 2 * slopeSq :=
    Real.sq_sqrt (by positivity)
  change height + Real.log (1 + profileLapse scale height ^ 2 * slopeSq) / 8 = value at hequation
  rw [← hsquare, Real.log_pow] at hequation
  norm_num at hequation
  have hlog : Real.log root = 4 * (value - height) := by linarith only [hequation]
  change root = _
  rw [← hlog, Real.exp_log hpositive]

theorem profileCapillarySlope_eq_root_difference (scale height : ℝ) {slopeSq : ℝ}
    (hslope : 0 ≤ slopeSq) :
    profileCapillarySlope scale height slopeSq =
      (profileRootDenominator scale height slopeSq -
        (profileRootDenominator scale height slopeSq)⁻¹) / profileLapse scale height := by
  let root := profileRootDenominator scale height slopeSq
  let lapseValue := profileLapse scale height
  have hroot : 0 < root := zero_lt_one.trans_le (one_le_profileRootDenominator scale height hslope)
  have hlapse : 0 < lapseValue := profileLapse_pos scale height
  have hsquare : root ^ 2 = 1 + lapseValue ^ 2 * slopeSq := Real.sq_sqrt (by positivity)
  change lapseValue * slopeSq / root = (root - root⁻¹) / lapseValue
  calc
    _ = (root ^ 2 - 1) / (lapseValue * root) := by
      rw [hsquare, add_sub_cancel_left]
      field_simp [hroot.ne', hlapse.ne']
    _ = _ := by
      field_simp [hroot.ne', hlapse.ne']

private theorem profileCapillarySlope_nonneg (scale height : ℝ) {slopeSq : ℝ}
    (hslope : 0 ≤ slopeSq) : 0 ≤ profileCapillarySlope scale height slopeSq := by
  exact div_nonneg (mul_nonneg (profileLapse_pos scale height).le hslope)
    ((zero_lt_one.trans_le (one_le_profileRootDenominator scale height hslope)).le)

private theorem profileCapillarySlope_lower_of_root_ge_two
    {scale : ℝ} (hscale : 0 < scale) (height : ℝ) {slopeSq : ℝ} (hslope : 0 ≤ slopeSq)
    (hroot : 2 ≤ profileRootDenominator scale height slopeSq) :
    profileRootDenominator scale height slopeSq / (2 * Real.exp 1) ≤
      profileCapillarySlope scale height slopeSq := by
  let root := profileRootDenominator scale height slopeSq
  let lapseValue := profileLapse scale height
  have hrootPos : 0 < root := (show (0 : ℝ) < 2 by norm_num).trans_le hroot
  have hlapse : 0 < lapseValue := profileLapse_pos scale height
  have hinverse : root⁻¹ ≤ 1 := (inv_le_one₀ hrootPos).mpr (by linarith only [hroot])
  have hhalf : root / 2 ≤ root - root⁻¹ := by linarith only [hroot, hinverse]
  have hlapseUpper : lapseValue ≤ Real.exp 1 := profileLapse_le_exp_one hscale height
  rw [profileCapillarySlope_eq_root_difference scale height hslope]
  calc
    root / (2 * Real.exp 1) = (root / 2) / Real.exp 1 := by ring
    _ ≤ (root / 2) / lapseValue :=
      div_le_div_of_nonneg_left (half_pos hrootPos).le hlapse hlapseUpper
    _ ≤ (root - root⁻¹) / lapseValue := div_le_div_of_nonneg_right hhalf hlapse.le

/-- A cutoff level depending on the fixed floor and penalty bound makes the
source coercive on the entire high-value region. -/
theorem exists_uniform_profile_cutoff_threshold
    (floor scale penaltyBound delta capillarity : ℝ)
    (hscale : 0 < scale) (hdelta : 0 < delta) (hcapillarity : 0 < capillarity) :
    ∃ threshold > (0 : ℝ), ∀ (height value slopeSq quadratic positiveLoad activation penalty : ℝ),
      0 ≤ slopeSq → heightResidual (profileLapse scale) slopeSq height = value →
      threshold ≤ value → 0 ≤ activation → activation ≤ 1 →
      (0 < activation → height ≤ floor + scale⁻¹) →
      0 ≤ penalty → penalty ≤ penaltyBound →
      delta * quadratic + positiveLoad + delta * capillarity *
          profileCapillarySlope scale height slopeSq / 2 ≤
        delta * (quadratic + capillarity * profileCapillarySlope scale height slopeSq) +
          positiveLoad - activation * penalty := by
  let required := max 2 (4 * Real.exp 1 * penaltyBound / (delta * capillarity))
  let threshold := max 1 (floor + scale⁻¹ + Real.log required / 4)
  refine ⟨threshold, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro height value slopeSq quadratic positiveLoad activation penalty
    hslope hequation hvalue hactivation hactivationUpper hactive hpenalty hpenaltyBound
  have hfactor : 0 < delta * capillarity := mul_pos hdelta hcapillarity
  have hexponential : 0 < Real.exp 1 := Real.exp_pos _
  have hbudget : activation * penalty ≤
      delta * capillarity * profileCapillarySlope scale height slopeSq / 2 := by
    rcases hactivation.eq_or_lt with hzero | hpositive
    · rw [← hzero, zero_mul]
      exact div_nonneg (mul_nonneg hfactor.le (profileCapillarySlope_nonneg scale height hslope)) (by norm_num)
    · have hheight := hactive hpositive
      have hrequired : 0 < required := (show (0 : ℝ) < 2 by norm_num).trans_le (le_max_left _ _)
      have hvalueLower := (le_max_right (1 : ℝ) (floor + scale⁻¹ + Real.log required / 4)).trans hvalue
      have hlog : Real.log required ≤ 4 * (value - height) := by linarith only [hheight, hvalueLower]
      have hroot : required ≤ profileRootDenominator scale height slopeSq := by
        rw [profileRootDenominator_eq_exp hslope hequation, ← Real.exp_log hrequired]
        exact Real.exp_le_exp.mpr hlog
      have hrootLarge : 2 ≤ profileRootDenominator scale height slopeSq :=
        (le_max_left _ _).trans hroot
      have hlower := profileCapillarySlope_lower_of_root_ge_two hscale height hslope hrootLarge
      have hrequiredBound :
          4 * Real.exp 1 * penaltyBound / (delta * capillarity) ≤
            profileRootDenominator scale height slopeSq := (le_max_right _ _).trans hroot
      have hproductBound := (div_le_iff₀ hfactor).mp hrequiredBound
      have hlowerProduct := (div_le_iff₀ (mul_pos (by norm_num) hexponential)).mp hlower
      have hpenaltyBySlope : penaltyBound ≤
          delta * capillarity * profileCapillarySlope scale height slopeSq / 2 := by
        apply (le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).mpr
        have hmult := mul_le_mul_of_nonneg_right hlowerProduct hfactor.le
        apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.exp 1 by positivity)
        nlinarith only [hproductBound.trans hmult]
      exact (mul_le_of_le_one_left hpenalty hactivationUpper).trans
        (hpenaltyBound.trans hpenaltyBySlope)
  linarith only [hbudget]

/-- On a compact patch with a positive lower load, the same capillarity
controls the graph denominator even where the squared slope is small. -/
theorem profile_load_controls_rootDenominator
    {scale : ℝ} (hscale : 0 < scale) (height : ℝ) {slopeSq : ℝ} (hslope : 0 ≤ slopeSq)
    {delta capillarity lowerLoad positiveLoad : ℝ} (hdelta : 0 < delta)
    (hcapillarity : 0 < capillarity) (hlower : 0 < lowerLoad) (hload : lowerLoad ≤ positiveLoad) :
    let constant := min (lowerLoad / 2) (delta * capillarity / (4 * Real.exp 1))
    0 < constant ∧
      constant * profileRootDenominator scale height slopeSq ≤
        positiveLoad + delta * capillarity * profileCapillarySlope scale height slopeSq / 2 := by
  dsimp only
  let root := profileRootDenominator scale height slopeSq
  let constant := min (lowerLoad / 2) (delta * capillarity / (4 * Real.exp 1))
  have hconstant : 0 < constant := lt_min (half_pos hlower) (by positivity)
  have hroot : 0 < root := zero_lt_one.trans_le (one_le_profileRootDenominator scale height hslope)
  have hcap := profileCapillarySlope_nonneg scale height hslope
  have hfactor : 0 < delta * capillarity := mul_pos hdelta hcapillarity
  change 0 < constant ∧ constant * root ≤
    positiveLoad + delta * capillarity * profileCapillarySlope scale height slopeSq / 2
  refine ⟨hconstant, ?_⟩
  rcases le_total root 2 with hsmall | hlarge
  · calc
      constant * root ≤ (lowerLoad / 2) * 2 :=
        mul_le_mul (min_le_left _ _) hsmall hroot.le (half_pos hlower).le
      _ = lowerLoad := by ring
      _ ≤ _ := le_add_of_le_of_nonneg hload (div_nonneg (mul_nonneg hfactor.le hcap) (by norm_num))
  · have hcapLower := profileCapillarySlope_lower_of_root_ge_two hscale height hslope hlarge
    calc
      constant * root ≤ (delta * capillarity / (4 * Real.exp 1)) * root :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hroot.le
      _ = (delta * capillarity / 2) * (root / (2 * Real.exp 1)) := by ring
      _ ≤ (delta * capillarity / 2) * profileCapillarySlope scale height slopeSq :=
        mul_le_mul_of_nonneg_left hcapLower (half_pos hfactor).le
      _ ≤ _ := by linarith only [hlower.trans_le hload]

end JSPPenrose.ClosedFloorEstimates
