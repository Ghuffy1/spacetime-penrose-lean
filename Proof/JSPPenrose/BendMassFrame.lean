import JSPPenrose.BendMass

/-! Regularity in the mass parameter of the unit normal, tangent vectors and connection fields. -/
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

variable {b : Boost} (W : BendWindow b) {x : E}

local notation "U" => ℝ × E
variable {m : ℝ}


theorem BendPoint.loc (h : BendPoint m x) :
    ContDiffAt ℝ ∞ (fun c : U => W.space c.2) (m,x) :=
  (W.space_smooth h.pos).comp (f := Prod.snd) (m,x) contDiffAt_snd

theorem BendPoint.shift (h : BendPoint m x) :
    ContDiffAt ℝ ∞ (fun c : U => shiftVec c.1 (W.space c.2) (W.tilt c.2)) (m,x) := by
  have hd : sizeAt m ‖W.space x‖ ≠ 0 := by
    have := h.lo W
    unfold sizeAt
    positivity
  exact ((h.lapse W).div (h.size W) hd).smul ((W.tilt_smooth h.pos).comp (f := Prod.snd) (m,x) contDiffAt_snd)

theorem BendPoint.unit (h : BendPoint m x) :
    ContDiffAt ℝ ∞ (fun c : U => (W.frame c.1).normal c.2) (m,x) := by
  have hv := h.shift W
  have hs : ContDiffAt ℝ ∞ (fun c : U => shiftSq c.1 b.γ (W.space c.2) (W.tilt c.2)) (m,x) :=
    contDiffAt_const.sub (hv.inner ℝ hv)
  have hu := h.normal W
  exact ((hs.sqrt hu.ne').inv (Real.sqrt_pos.mpr hu).ne').smul (contDiffAt_const.prodMk hv)

theorem BendPoint.tangent (h : BendPoint m x) (i : I) :
    ContDiffAt ℝ ∞ (fun c : U => (W.frame c.1).tangent i c.2) (m,x) :=
  ((h.lapse W).mul ((space_smooth (W.time_smooth h.pos) i).comp (f := Prod.snd) (m,x) contDiffAt_snd)).prodMk
    ((h.size W).smul ((space_smooth (W.space_smooth h.pos) i).comp (f := Prod.snd) (m,x) contDiffAt_snd))

theorem BendPoint.time_field (h : BendPoint m x) :
    ContDiffAt ℝ ∞ (fun c : U => timeField c.1 W.space c.2) (m,x) := by
  have hp := h.potential W
  have hn := h.radius W
  exact ((contDiffAt_const.mul hp).div (((hn.pow 2).mul (contDiffAt_const.sub hp)).mul
    ((contDiffAt_const.add hp).pow 3)) (by
      change ‖W.space x‖^2 * (1-potentialAt m ‖W.space x‖) * (1+potentialAt m ‖W.space x‖)^3 ≠ 0
      have := h.lo W
      have := sub_pos.mpr (h.hi W)
      have := h.spatial W
      positivity)).smul (h.loc W)

theorem BendPoint.space_field (h : BendPoint m x) :
    ContDiffAt ℝ ∞ (fun c : U => spaceField c.1 W.space c.2) (m,x) := by
  have hp := h.potential W
  have hn := h.radius W
  exact ((contDiffAt_const.mul hp).neg.div ((hn.pow 2).mul
    ((contDiffAt_const.add hp).pow 3)) (by
      change ‖W.space x‖^2 * (1+potentialAt m ‖W.space x‖)^3 ≠ 0
      have := h.lo W
      have := h.spatial W
      positivity)).smul (h.loc W)

end JSPPenrose.RestCorrection
