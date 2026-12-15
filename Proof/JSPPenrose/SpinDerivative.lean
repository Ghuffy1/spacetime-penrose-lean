import JSPPenrose.SpacePartRules

/-! Product rule for a variable orthonormal frame connection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

local notation "V" => World
local notation "∂ᵥ" => spacePart


variable {x : E} {A B : E → E} {U W : E → V}

theorem spin_smooth (hA : ContDiffAt ℝ ∞ A x) (hB : ContDiffAt ℝ ∞ B x)
    (hU : ContDiffAt ℝ ∞ U x) (hW : ContDiffAt ℝ ∞ W x) :
    ContDiffAt ℝ ∞ (fun z => spin (A z) (B z) (U z) (W z)) x := by
  exact (hU.fst.mul (hA.inner ℝ hW.snd)).prodMk
    ((((hU.fst.mul hW.fst).smul hA).add ((hB.inner ℝ hW.snd).smul hU.snd)).sub
      ((hU.snd.inner ℝ hW.snd).smul hB))

theorem spin_deriv (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (hU : DifferentiableAt ℝ U x) (hW : DifferentiableAt ℝ W x) (i : I) :
    ∂ᵥ i (fun z => spin (A z) (B z) (U z) (W z)) x =
      spin (∂ᵥ i A x) (∂ᵥ i B x) (U x) (W x) +
      spin (A x) (B x) (∂ᵥ i U x) (W x) +
      spin (A x) (B x) (U x) (∂ᵥ i W x) := by
  have h₁ := (hU.fst.fun_mul hW.fst).fun_smul hA
  have h₂ := (hB.inner ℝ hW.snd).fun_smul hU.snd
  have h₃ := (hU.snd.inner ℝ hW.snd).fun_smul hB
  unfold spin
  rw [space_pair (hU.fst.fun_mul (hA.inner ℝ hW.snd)) ((h₁.fun_add h₂).fun_sub h₃),
    space_sub (h₁.fun_add h₂) h₃,space_add h₁ h₂,space_smul (hU.fst.fun_mul hW.fst) hA,
    space_smul (hB.inner ℝ hW.snd) hU.snd,space_smul (hU.snd.inner ℝ hW.snd) hB,
    space_mul hU.fst (hA.inner ℝ hW.snd),space_mul hU.fst hW.fst,
    space_inner hA hW.snd,space_inner hB hW.snd,space_inner hU.snd hW.snd]
  simp only [space_first hU,space_second_proj hU,space_first hW,space_second_proj hW]
  apply Prod.ext
  · simp only [Prod.fst_add]
    ring
  · simp only [Prod.snd_add]
    module

end JSPPenrose.RestCorrection
