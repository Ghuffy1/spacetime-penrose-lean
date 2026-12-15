import JSPPenrose.TaperedData
import JSPPenrose.CollarSqueeze

/-! An interior taper is identically zero around the terminal slice and identically one away from a compact interval. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


def terminalWindow (t : ℝ) := floorPenalty (16*t-57/4) + (1 - floorPenalty (8*t-9))

theorem terminalWindow.smooth : ContDiff ℝ (⊤:ℕ∞) terminalWindow :=
  (floorPenalty_properties.1.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).add
    (contDiff_const.sub (floorPenalty_properties.1.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))

theorem terminalWindow.at_left {t : ℝ} (ht : t ≤ 57/64) : terminalWindow t = 1 := by
  unfold terminalWindow floorPenalty
  rw [Real.smoothTransition.zero_of_nonpos (show 16*t-57/4 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show 8*t-9 ≤ 0 by linarith)]
  ring

theorem terminalWindow.at_right {t : ℝ} (ht : 5/4 ≤ t) : terminalWindow t = 1 := by
  unfold terminalWindow floorPenalty
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 16*t-57/4 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 8*t-9 by linarith)]
  ring

theorem terminalWindow.at_end {t : ℝ} (ht : t ∈ Icc (61/64 : ℝ) (9/8)) :
    terminalWindow t = 0 := by
  unfold terminalWindow floorPenalty
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 16*t-57/4 by linarith [ht.1]),
    Real.smoothTransition.zero_of_nonpos (show 8*t-9 ≤ 0 by linarith [ht.2])]
  ring

theorem terminalWindow.bounds (t : ℝ) : terminalWindow t ∈ Icc (0:ℝ) 1 := by
  unfold terminalWindow floorPenalty
  rcases le_total t 1 with h|h
  · rw [Real.smoothTransition.zero_of_nonpos (show 8*t-9 ≤ 0 by linarith), sub_zero,
      sub_self,add_zero]
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 16*t-57/4 by linarith),
    sub_self,zero_add,sub_sub_cancel]
  exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

def stretchSpeed (C t : ℝ) := Real.sqrt (1 + (C * deriv terminalWindow t)^2)

theorem stretchSpeed.positive (C t : ℝ) : 0 < stretchSpeed C t := by
  unfold stretchSpeed
  positivity

theorem stretchSpeed.sq (C t : ℝ) :
    stretchSpeed C t ^ 2 = 1 + (C * deriv terminalWindow t)^2 :=
  Real.sq_sqrt (by positivity)

theorem stretchSpeed.smooth (C : ℝ) : ContDiff ℝ (⊤:ℕ∞) (stretchSpeed C) := by
  have hd := (contDiff_infty_iff_deriv.mp terminalWindow.smooth).2
  exact (contDiff_const.add ((contDiff_const.mul hd).pow 2)).sqrt (fun _ => by positivity)

def stretchTime (C u t : ℝ) := u + ∫ x in u..t, stretchSpeed C x

theorem stretchTime.fixed (C u : ℝ) : stretchTime C u u = u := by simp [stretchTime]

theorem stretchTime.derivative (C u t : ℝ) :
    HasDerivAt (stretchTime C u) (stretchSpeed C t) t := by
  have h := (stretchSpeed.smooth C).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable u t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add u

theorem stretchTime.smooth (C u : ℝ) : ContDiff ℝ (⊤:ℕ∞) (stretchTime C u) := by
  rw [contDiff_infty_iff_deriv]
  have he : deriv (stretchTime C u) = stretchSpeed C :=
    funext fun t => (stretchTime.derivative C u t).deriv
  rw [he]
  exact ⟨fun t => (stretchTime.derivative C u t).differentiableAt,stretchSpeed.smooth C⟩

theorem stretchTime.monotone_strict (C u : ℝ) : StrictMono (stretchTime C u) :=
  strictMono_of_deriv_pos (fun t => by
    rw [(stretchTime.derivative C u t).deriv]
    exact stretchSpeed.positive _ _)

end JSPPenrose.FixedProfileJet.ExhaustionData
