import JSPPenrose.RepairProfile

/-! The physical conformal factor is smooth and constant in the core with an exact tail and uniform size bound. -/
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

def repairValue (B C R ε r : ℝ) := 1 + ε/R * repairProfile B C (r/R)

def repairFactor (B C R ε : ℝ) (z : E) := repairValue B C R ε ‖z‖

theorem repairValue_smooth (B C R ε : ℝ) : ContDiff ℝ ∞ (repairValue B C R ε) :=
  contDiff_const.add (contDiff_const.mul ((repairProfile_smooth _ _).comp
    (contDiff_id.div_const R)))

theorem repairValue_early (B C ε : ℝ) (hR : 0 < R) (hr : r ≤ 3*R/4) :
    repairValue B C R ε r = repairValue B C R ε 0 := by
  rw [repairValue,repairValue,zero_div,repairProfile_early B C ((div_le_iff₀ hR).mpr (by linarith))]

theorem repairValue_late (C ε : ℝ) (hB : 0 ≤ B) (hR : 0 < R) (hr : (B+1)*R ≤ r) :
    repairValue B C R ε r = 1 + ε/(r+R) := by
  have hp : 0 < r+R := by nlinarith
  rw [repairValue,repairProfile_late C hB ((le_div_iff₀ hR).mpr hr),
    div_add_one hR.ne',one_div,inv_div]
  field_simp

theorem repairValue_one (C r : ℝ) (hB : 0 ≤ B) (hR : 0 < R) (he : 0 < ε) :
    1 < repairValue B C R ε r :=
  lt_add_of_pos_right _ (mul_pos (div_pos he hR) (repairProfile_pos C hB _))

theorem repairValue_bound (B C : ℝ) (hr : 0 ≤ r) (hR : 0 < R) (he : 0 < ε) :
    repairValue B C R ε r ≤ repairValue B C R ε 0 := by
  rw [repairValue,repairValue,zero_div]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (repairProfile_antitone B C (div_nonneg hr hR.le)) (div_pos he hR).le) _

theorem repairValue_limit (B C ε : ℝ) :
    Tendsto (fun s : ℝ => repairValue B C s ε 0) atTop (𝓝 1) := by
  simp only [repairValue,zero_div]
  simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := ε) |>.div_atTop tendsto_id).mul_const (repairProfile B C 0)))

theorem repairFactor_early (B C ε : ℝ) (hR : 0 < R) (hx : ‖x‖ ≤ 3*R/4) :
    repairFactor B C R ε x = repairValue B C R ε 0 :=
  repairValue_early B C ε hR hx

theorem repairFactor_smooth (B C ε : ℝ) (hR : 0 < R) :
    ContDiff ℝ ∞ (repairFactor B C R ε) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hx : z = 0
  · subst z
    apply (contDiffAt_const (c := repairValue B C R ε 0)).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0:E) (show 0 < 3*R/4 by positivity)] with y hy
    exact repairFactor_early B C ε hR (by simpa using (mem_ball.mp hy).le)
  exact (repairValue_smooth B C R ε).contDiffAt.comp z (contDiffAt_norm ℝ hx)

end JSPPenrose.RestCorrection
