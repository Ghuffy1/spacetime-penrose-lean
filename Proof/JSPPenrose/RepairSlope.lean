import JSPPenrose.RepairFactor

/-! The first two scalar derivatives with all physical scale factors explicit. -/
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


variable {B C t m R ε r : ℝ} {x : E}

def repairSlope (B C R ε r : ℝ) := -(ε / R^2) * repairSpeed B C (r/R)

theorem repairValue_deriv (B C R ε r : ℝ) :
    HasDerivAt (repairValue B C R ε) (repairSlope B C R ε r) r := by
  have hg := (repairProfile_deriv B C (r/R)).comp r ((hasDerivAt_id' r).div_const R)
  have h := (hg.const_mul (ε/R)).const_add 1
  convert h using 1
  · rfl
  unfold repairSlope
  ring

theorem repairSlope_deriv (B C R ε r : ℝ) :
    HasDerivAt (repairSlope B C R ε)
      (-(ε / R^3) * deriv (repairSpeed B C) (r/R)) r := by
  have hg := (((repairSpeed_smooth B C).differentiable (by simp) (r/R)).hasDerivAt.comp
    r ((hasDerivAt_id' r).div_const R)).const_mul (-(ε/R^2))
  convert hg using 1
  · rfl
  ring

theorem repairSlope_nonpos (B C R r : ℝ) (he : 0 < ε) :
    repairSlope B C R ε r ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg he.le (sq_nonneg _)))
    (repairSpeed_nonneg _ _ _)

theorem repairSpeed_floor (B C : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ s ∈ Icc (1:ℝ) 4, d ≤ repairSpeed B C s := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (1:ℝ) ≤ 4)) (repairSpeed_smooth B C).continuous.continuousOn
  exact ⟨_,repairSpeed_pos B C hu.1,fun _ hs => hm hs⟩

end JSPPenrose.RestCorrection
