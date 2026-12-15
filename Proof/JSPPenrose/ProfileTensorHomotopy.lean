module

public import JSPPenrose.ConstantTraceInitialData
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! A continuous tensor path synchronized with the existing second-map source factor. -/

@[expose] public section

namespace JSPPenrose.ProfileHomotopy

noncomputable section

open Manifold
open scoped ContDiff Manifold

def tensorFactor (parameter : ℝ) : ℝ :=
  min 1 (max 0 ((3 - parameter) / 2))

def sourceFactor (parameter : ℝ) : ℝ :=
  min 1 (4 - parameter)

theorem tensorFactor_continuous : Continuous tensorFactor := by
  exact continuous_const.min
    (continuous_const.max ((continuous_const.sub continuous_id).div_const 2))

theorem sourceFactor_continuous : Continuous sourceFactor :=
  continuous_const.min (continuous_const.sub continuous_id)

theorem tensorFactor_nonneg (parameter : ℝ) : 0 ≤ tensorFactor parameter :=
  le_min (by norm_num) (le_max_left _ _)

theorem tensorFactor_le_one (parameter : ℝ) : tensorFactor parameter ≤ 1 :=
  min_le_left _ _

theorem tensorFactor_eq_one_of_le_one {parameter : ℝ} (hparameter : parameter ≤ 1) :
    tensorFactor parameter = 1 := by
  unfold tensorFactor
  apply min_eq_left
  exact (show (1 : ℝ) ≤ (3 - parameter) / 2 by linarith).trans (le_max_right _ _)

theorem tensorFactor_eq_middle {parameter : ℝ}
    (hlower : 1 ≤ parameter) (hupper : parameter ≤ 3) :
    tensorFactor parameter = (3 - parameter) / 2 := by
  unfold tensorFactor
  rw [max_eq_right (by linarith), min_eq_right (by linarith)]

theorem tensorFactor_eq_zero_of_three_le {parameter : ℝ} (hparameter : 3 ≤ parameter) :
    tensorFactor parameter = 0 := by
  unfold tensorFactor
  rw [max_eq_left (by linarith)]
  norm_num

@[simp] theorem tensorFactor_zero : tensorFactor 0 = 1 := by
  norm_num [tensorFactor]

@[simp] theorem tensorFactor_one : tensorFactor 1 = 1 := by
  norm_num [tensorFactor]

@[simp] theorem tensorFactor_three : tensorFactor 3 = 0 := by
  norm_num [tensorFactor]

@[simp] theorem tensorFactor_four : tensorFactor 4 = 0 := by
  norm_num [tensorFactor]

theorem sourceFactor_nonneg {parameter : ℝ} (hparameter : parameter ≤ 4) :
    0 ≤ sourceFactor parameter :=
  le_min (by norm_num) (by linarith)

theorem sourceFactor_le_one (parameter : ℝ) : sourceFactor parameter ≤ 1 :=
  min_le_left _ _

theorem sourceFactor_eq_one_of_le_three {parameter : ℝ} (hparameter : parameter ≤ 3) :
    sourceFactor parameter = 1 := by
  unfold sourceFactor
  apply min_eq_left
  linarith

theorem sourceFactor_eq_one_of_tensorFactor_pos {parameter : ℝ}
    (hpositive : 0 < tensorFactor parameter) : sourceFactor parameter = 1 := by
  by_cases hparameter : parameter ≤ 3
  · exact sourceFactor_eq_one_of_le_three hparameter
  · have hzero := tensorFactor_eq_zero_of_three_le (le_of_lt (lt_of_not_ge hparameter))
    linarith

theorem tensorFactor_eq_zero_of_sourceFactor_lt_one {parameter : ℝ}
    (hsource : sourceFactor parameter < 1) : tensorFactor parameter = 0 := by
  by_cases hparameter : parameter ≤ 3
  · have hone := sourceFactor_eq_one_of_le_three hparameter
    linarith
  · exact tensorFactor_eq_zero_of_three_le (le_of_lt (lt_of_not_ge hparameter))

@[simp] theorem sourceFactor_zero : sourceFactor 0 = 1 := by
  norm_num [sourceFactor]

@[simp] theorem sourceFactor_three : sourceFactor 3 = 1 := by
  norm_num [sourceFactor]

@[simp] theorem sourceFactor_four : sourceFactor 4 = 0 := by
  norm_num [sourceFactor]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def dataAt (data : SmoothInitialData M) (parameter : ℝ) : SmoothInitialData M :=
  data.affineSecondFundamental (tensorFactor parameter) 0

@[simp] theorem dataAt_metric (data : SmoothInitialData M) (parameter : ℝ) :
    (dataAt data parameter).metric = data.metric := rfl

theorem dataAt_tensor (data : SmoothInitialData M) (parameter : ℝ) (point : M) :
    (dataAt data parameter).secondFundamentalForm point =
      tensorFactor parameter • data.secondFundamentalForm point := by
  ext v w
  change tensorFactor parameter * data.secondFundamentalForm point v w + 0 * _ = _
  simp only [zero_mul, add_zero]
  rfl

theorem dataAt_tensor_apply_continuous (data : SmoothInitialData M) (point : M)
    (first second : SpatialTangent point) :
    Continuous (fun parameter : ℝ =>
      (dataAt data parameter).secondFundamentalForm point first second) := by
  have hcontinuous : Continuous (fun parameter : ℝ =>
      tensorFactor parameter * data.secondFundamentalForm point first second) :=
    tensorFactor_continuous.mul continuous_const
  simpa only [dataAt, SmoothInitialData.affineSecondFundamental_apply, zero_mul, add_zero] using
    hcontinuous

theorem dataAt_tensor_eq_zero_of_tensor_eq_zero (data : SmoothInitialData M)
    (parameter : ℝ) {point : M} (hzero : data.secondFundamentalForm point = 0) :
    (dataAt data parameter).secondFundamentalForm point = 0 := by
  rw [dataAt_tensor, hzero]
  ext v w
  exact mul_zero _

theorem dataAt_tensor_eq_zero_of_three_le (data : SmoothInitialData M)
    {parameter : ℝ} (hparameter : 3 ≤ parameter) (point : M) :
    (dataAt data parameter).secondFundamentalForm point = 0 := by
  rw [dataAt_tensor, tensorFactor_eq_zero_of_three_le hparameter]
  ext v w
  exact zero_mul _

@[simp] theorem dataAt_initial_tensor (data : SmoothInitialData M) (point : M) :
    (dataAt data 0).secondFundamentalForm point = data.secondFundamentalForm point := by
  rw [dataAt_tensor, tensorFactor_zero, one_smul]

end

end JSPPenrose.ProfileHomotopy
