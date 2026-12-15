import JSPPenrose.StaticRadii
import JSPPenrose.RadialDerivative

/-! The isotropic Schwarzschild exterior and its pulled-back radial coefficients. -/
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


variable {x : E} {Y : E → E} {m s r : ℝ}

variable {y : E}

structure ExteriorPoint (m : ℝ) (y : E) : Prop where
  mass : 0 < m
  outside : m/2 < ‖y‖

theorem ExteriorPoint.pos (h : ExteriorPoint m y) : 0 < ‖y‖ :=
  lt_trans (half_pos h.mass) h.outside

theorem ExteriorPoint.lo (h : ExteriorPoint m y) : 0 ≤ potentialAt m ‖y‖ :=
  mul_nonneg (half_pos h.mass).le (inv_nonneg.mpr h.pos.le)

theorem ExteriorPoint.hi (h : ExteriorPoint m y) : potentialAt m ‖y‖ < 1 := by
  unfold potentialAt
  rw [← div_eq_mul_inv,div_lt_one h.pos]
  exact h.outside

theorem ExteriorPoint.size (h : ExteriorPoint m y) : 0 < sizeAt m ‖y‖ := by
  have := h.lo
  unfold sizeAt
  positivity

theorem ExteriorPoint.lapse (h : ExteriorPoint m y) : 0 < lapseAt m ‖y‖ := by
  have := h.lo
  exact div_pos (sub_pos.mpr h.hi) (by positivity)

theorem ExteriorPoint.sizes (h : ExteriorPoint m y) : lapseAt m ‖y‖ ≤ sizeAt m ‖y‖ := by
  have := h.lo
  unfold lapseAt staticLapse sizeAt
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [pow_nonneg this 3]

theorem ExteriorPoint.potential_smooth (h : ExteriorPoint m (Y x)) (hy : ContDiffAt ℝ ∞ Y x) :
    ContDiffAt ℝ ∞ (fun z => potentialAt m ‖Y z‖) x :=
  contDiffAt_const.mul ((hy.norm ℝ (norm_pos_iff.mp h.pos)).inv h.pos.ne')

theorem ExteriorPoint.size_smooth (h : ExteriorPoint m (Y x)) (hy : ContDiffAt ℝ ∞ Y x) :
    ContDiffAt ℝ ∞ (fun z => sizeAt m ‖Y z‖) x :=
  (contDiffAt_const.add (h.potential_smooth hy)).pow 2

theorem ExteriorPoint.lapse_smooth (h : ExteriorPoint m (Y x)) (hy : ContDiffAt ℝ ∞ Y x) :
    ContDiffAt ℝ ∞ (fun z => lapseAt m ‖Y z‖) x :=
  (contDiffAt_const.sub (h.potential_smooth hy)).div
    (contDiffAt_const.add (h.potential_smooth hy)) (by
      change 1 + potentialAt m ‖Y x‖ ≠ 0
      have := h.lo
      positivity)

def timeField (m : ℝ) (Y : E → E) (z : E) := timeAt m ‖Y z‖ • Y z
def spaceField (m : ℝ) (Y : E → E) (z : E) := spaceAt m ‖Y z‖ • Y z

theorem ExteriorPoint.time_smooth (h : ExteriorPoint m (Y x)) (hy : ContDiffAt ℝ ∞ Y x) :
    ContDiffAt ℝ ∞ (timeField m Y) x := by
  have hp := h.potential_smooth hy
  have hn := hy.norm ℝ (norm_pos_iff.mp h.pos)
  exact ((contDiffAt_const.mul hp).div (((hn.pow 2).mul (contDiffAt_const.sub hp)).mul
    ((contDiffAt_const.add hp).pow 3)) (by
      change ‖Y x‖^2 * (1-potentialAt m ‖Y x‖) * (1+potentialAt m ‖Y x‖)^3 ≠ 0
      have := h.lo
      have := sub_pos.mpr h.hi
      have := h.pos
      positivity)).smul hy

theorem ExteriorPoint.space_smooth (h : ExteriorPoint m (Y x)) (hy : ContDiffAt ℝ ∞ Y x) :
    ContDiffAt ℝ ∞ (spaceField m Y) x := by
  have hp := h.potential_smooth hy
  have hn := hy.norm ℝ (norm_pos_iff.mp h.pos)
  exact ((contDiffAt_const.mul hp).neg.div ((hn.pow 2).mul
    ((contDiffAt_const.add hp).pow 3)) (by
      change ‖Y x‖^2 * (1+potentialAt m ‖Y x‖)^3 ≠ 0
      have := h.lo
      have := h.pos
      positivity)).smul hy

end JSPPenrose.RestCorrection
