import JSPPenrose.TraceRelaxedSets

/-! Smooth nondecreasing ramps used for contact localization at a fixed negative level. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise


def ramp (k : ℝ) (m : ℕ) (t : ℝ) :=
  Real.smoothTransition ((t - (k + slack m/2)) / (slack m/2))

variable {k t : ℝ} {m : ℕ}

theorem ramp_smooth (k : ℝ) (m : ℕ) : ContDiff ℝ 2 (ramp k m) :=
  (Real.smoothTransition.contDiff (n:=2)).comp
    ((contDiff_id.sub contDiff_const).div_const _)

theorem ramp_mono (k : ℝ) (m : ℕ) : Monotone (ramp k m) := by
  intro a b hab
  exact Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith only [hab]) (half_pos (slack_pos _)).le)

theorem ramp_nonneg (k : ℝ) (m : ℕ) (t : ℝ) : 0 ≤ ramp k m t :=
  Real.smoothTransition.nonneg _

theorem ramp_zero (h : t ≤ k + slack m/2) : ramp k m t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (half_pos (slack_pos _)).le)

theorem ramp_one (h : k + slack m ≤ t) : ramp k m t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (half_pos (slack_pos _))).mpr (by linarith))

theorem lt_of_ramp (h : ramp k m t < 1) : t < k + slack m :=
  lt_of_not_ge fun he => h.ne (ramp_one he)

end JSPPenrose.FixedProfileJet.Exterior
