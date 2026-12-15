module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
The scalar height in the coupled lapse equation exists uniquely for every
nonnegative squared gradient. Its interval bound follows from a uniform
bound for the continuous nonnegative monotone lapse.
-/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Set

def heightResidual (lapse : ℝ → ℝ) (normSq height : ℝ) : ℝ :=
  height + Real.log (1 + lapse height ^ 2 * normSq) / 8

theorem heightResidual_continuous (lapse : ℝ → ℝ) (hlapse : Continuous lapse)
    {normSq : ℝ} (hnormSq : 0 ≤ normSq) : Continuous (heightResidual lapse normSq) := by
  have hargument : Continuous (fun height => 1 + lapse height ^ 2 * normSq) :=
    continuous_const.add ((hlapse.pow 2).mul continuous_const)
  exact continuous_id.add ((hargument.log (fun height => ne_of_gt (by positivity))).div_const 8)

theorem heightResidual_strictMono (lapse : ℝ → ℝ)
    (hnonnegative : ∀ height, 0 ≤ lapse height) (hmonotone : Monotone lapse)
    {normSq : ℝ} (hnormSq : 0 ≤ normSq) : StrictMono (heightResidual lapse normSq) := by
  intro first second hlt
  have hlapse := hmonotone hlt.le
  have hsquare : lapse first ^ 2 ≤ lapse second ^ 2 := by
    nlinarith [hnonnegative first, hnonnegative second]
  have hargument : 1 + lapse first ^ 2 * normSq ≤ 1 + lapse second ^ 2 * normSq :=
    by simpa only [add_comm] using add_le_add_left (mul_le_mul_of_nonneg_right hsquare hnormSq) 1
  have hlog := Real.log_le_log (by positivity : 0 < 1 + lapse first ^ 2 * normSq) hargument
  unfold heightResidual
  linarith

theorem exists_implicitHeight_in_interval (lapse : ℝ → ℝ) (hlapse : Continuous lapse)
    (hnonnegative : ∀ height, 0 ≤ lapse height) (upper : ℝ) (hupper : 0 ≤ upper)
    (hbounded : ∀ height, lapse height ≤ upper)
    (target normSq : ℝ) (hnormSq : 0 ≤ normSq) :
    ∃ height ∈ Icc (target - Real.log (1 + upper ^ 2 * normSq) / 8) target,
      heightResidual lapse normSq height = target := by
  let width := Real.log (1 + upper ^ 2 * normSq) / 8
  have hwidth : 0 ≤ width := by
    apply div_nonneg
    · exact Real.log_nonneg (by nlinarith [sq_nonneg upper])
    · norm_num
  have hinterval : target - width ≤ target := sub_le_self target hwidth
  have hlogBound (height : ℝ) :
      Real.log (1 + lapse height ^ 2 * normSq) ≤ Real.log (1 + upper ^ 2 * normSq) := by
    have hsquare : lapse height ^ 2 ≤ upper ^ 2 := by
      nlinarith [hnonnegative height, hbounded height]
    apply Real.log_le_log (by positivity)
    simpa only [add_comm] using add_le_add_left (mul_le_mul_of_nonneg_right hsquare hnormSq) 1
  have hlowerValue : heightResidual lapse normSq (target - width) ≤ target := by
    have hlog := hlogBound (target - width)
    dsimp only [heightResidual, width] at *
    linarith
  have hupperValue : target ≤ heightResidual lapse normSq target := by
    have hlog : 0 ≤ Real.log (1 + lapse target ^ 2 * normSq) :=
      Real.log_nonneg (by nlinarith [sq_nonneg (lapse target)])
    unfold heightResidual
    linarith
  obtain ⟨height, hheight, hequation⟩ := intermediate_value_Icc hinterval
    (heightResidual_continuous lapse hlapse hnormSq).continuousOn
      ⟨hlowerValue, hupperValue⟩
  exact ⟨height, hheight, hequation⟩

theorem existsUnique_implicitHeight (lapse : ℝ → ℝ) (hlapse : Continuous lapse)
    (hnonnegative : ∀ height, 0 ≤ lapse height) (hmonotone : Monotone lapse)
    (upper : ℝ) (hupper : 0 ≤ upper) (hbounded : ∀ height, lapse height ≤ upper)
    (target normSq : ℝ) (hnormSq : 0 ≤ normSq) :
    ∃! height, heightResidual lapse normSq height = target := by
  obtain ⟨height, _, hequation⟩ := exists_implicitHeight_in_interval lapse hlapse
    hnonnegative upper hupper hbounded target normSq hnormSq
  refine ⟨height, hequation, ?_⟩
  intro other hother
  exact (heightResidual_strictMono lapse hnonnegative hmonotone hnormSq).injective
    (hother.trans hequation.symm)

theorem implicitHeight_interval_of_equation (lapse : ℝ → ℝ)
    (hnonnegative : ∀ height, 0 ≤ lapse height)
    (upper : ℝ) (hupper : 0 ≤ upper) (hbounded : ∀ height, lapse height ≤ upper)
    {target normSq height : ℝ} (hnormSq : 0 ≤ normSq)
    (hequation : heightResidual lapse normSq height = target) :
    height ∈ Icc (target - Real.log (1 + upper ^ 2 * normSq) / 8) target := by
  have hlogNonnegative : 0 ≤ Real.log (1 + lapse height ^ 2 * normSq) :=
    Real.log_nonneg (by nlinarith [sq_nonneg (lapse height)])
  have hsquare : lapse height ^ 2 ≤ upper ^ 2 := by
    nlinarith [hnonnegative height, hbounded height]
  have hlogBound : Real.log (1 + lapse height ^ 2 * normSq) ≤
      Real.log (1 + upper ^ 2 * normSq) :=
    Real.log_le_log (by positivity)
      (by simpa only [add_comm] using add_le_add_left (mul_le_mul_of_nonneg_right hsquare hnormSq) 1)
  unfold heightResidual at hequation
  constructor <;> linarith

theorem implicitHeight_at_zero (lapse : ℝ → ℝ) (target : ℝ) :
    heightResidual lapse 0 target = target := by
  simp [heightResidual]

end

end JSPPenrose.CoupledWarp
