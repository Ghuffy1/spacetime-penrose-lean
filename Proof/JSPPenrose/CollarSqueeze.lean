import JSPPenrose.PreparedClassicalDouble

/-! An increasing collar reparametrization, affine on the attached side with arbitrarily small positive slope and exactly the identity past a prescribed width. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


def collarStep (d x : ℝ) := floorPenalty ((2*x-d)/d)

def squeeze (d a x : ℝ) := x - (1-a) * ∫ t in d..x, collarStep d t

variable {d a B : ℝ}

theorem collarStep_smooth (d : ℝ) : ContDiff ℝ (⊤:ℕ∞) (collarStep d) :=
  floorPenalty_properties.1.comp (show ContDiff ℝ (⊤:ℕ∞) (fun x : ℝ => (2*x-d)/d) by fun_prop)

theorem collarStep_range (d x : ℝ) : collarStep d x ∈ Icc (0:ℝ) 1 :=
  floorPenalty_properties.2.2.1 _

theorem collarStep_left (hd : 0 < d) {x : ℝ} (hx : x ≤ d/2) : collarStep d x = 1 := by
  have h : (2*x-d)/d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  rw [collarStep,floorPenalty,Real.smoothTransition.zero_of_nonpos h,sub_zero]

theorem collarStep_right (hd : 0 < d) {x : ℝ} (hx : d ≤ x) : collarStep d x = 0 :=
  floorPenalty_properties.2.2.2 _ ((le_div_iff₀ hd).mpr (by linarith))

theorem squeeze_derivative (d a x : ℝ) :
    HasDerivAt (squeeze d a) (1-(1-a)*collarStep d x) x := by
  have h := (collarStep_smooth d).continuous
  have hu := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable d x)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  exact (hasDerivAt_id' x).sub (hu.const_mul (1-a))

theorem squeeze_smooth (d a : ℝ) : ContDiff ℝ (⊤:ℕ∞) (squeeze d a) := by
  rw [contDiff_infty_iff_deriv]
  have he : deriv (squeeze d a) = fun x => 1-(1-a)*collarStep d x :=
    funext fun x => (squeeze_derivative d a x).deriv
  rw [he]
  exact ⟨fun x => (squeeze_derivative d a x).differentiableAt,
    contDiff_const.sub (contDiff_const.mul (collarStep_smooth d))⟩

theorem squeeze_right (hd : 0 < d) {x : ℝ} (hx : d ≤ x) : squeeze d a x = x := by
  have h : EqOn (collarStep d) (fun _ => 0) (uIcc d x) := by
    rw [uIcc_of_le hx]
    exact fun _ ht => collarStep_right hd ht.1
  rw [squeeze,intervalIntegral.integral_congr h,intervalIntegral.integral_const,
    smul_zero,mul_zero,sub_zero]

theorem squeeze_bounds (ha : 0 < a) (ha' : a ≤ 1) (d x : ℝ) :
    deriv (squeeze d a) x ∈ Ioc (0:ℝ) 1 := by
  rw [(squeeze_derivative d a x).deriv]
  obtain ⟨hl,hu⟩ := collarStep_range d x
  constructor
  · nlinarith only [ha,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ha')]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr ha') hl)

theorem squeeze_left (hd : 0 < d) (a : ℝ) {x : ℝ} (hx : x ≤ d/2) :
    deriv (squeeze d a) x = a := by
  rw [(squeeze_derivative d a x).deriv,collarStep_left hd hx]
  ring

end JSPPenrose.FixedProfileJet.ExhaustionData
