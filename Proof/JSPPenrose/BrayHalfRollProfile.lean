import JSPPenrose.BrayHalfRollBump

/-! The smoothing profile and its continuation across the unretained side. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Rounding
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {a b c d s t r u : ℝ}

theorem rad_late (h : 1 ≤ t) : radius t = t := by
  have hv : EqOn velocity (fun _ => (1:ℝ)) (uIcc 1 t) := by
    rw [uIcc_of_le h]
    exact fun _ hx => vel_late hx.1
  rw [radius,intervalIntegral.integral_congr hv,intervalIntegral.integral_const]
  simp

theorem rad_even (t : ℝ) : radius (-t) = radius t := by
  have h := intervalIntegral.integral_comp_neg (f:=velocity) (a:=0) (b:=t)
  simp only [vel_odd,neg_zero,intervalIntegral.integral_neg] at h
  have he : (∫ x in (0:ℝ)..-t, velocity x) = ∫ x in (0:ℝ)..t, velocity x := by
    rw [intervalIntegral.integral_symm,← h,neg_neg]
  have hc := vel_smooth.continuous
  rw [radius,radius,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 1 0) (hc.intervalIntegrable 0 (-t)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 1 0) (hc.intervalIntegrable 0 t),he]

theorem rad_abs : radius |t| = radius t := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,rad_even]

theorem rad_bounds (h : |t| ≤ 2) : radius t ∈ Icc (0:ℝ) 2 := by
  rw [← rad_abs]
  rcases le_total 1 |t| with hl|hl
  · rw [rad_late hl]
    exact ⟨abs_nonneg _,h⟩
  have hn : 0 ≤ ∫ x in |t|..1, velocity x :=
    intervalIntegral.integral_nonneg hl (fun _ hx => (vel_bounds ((abs_nonneg _).trans hx.1)).1)
  have hu : (∫ x in |t|..1, velocity x) ≤ ∫ _ in |t|..1, (1:ℝ) :=
    intervalIntegral.integral_mono_on hl (vel_smooth.continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun _ hx => (vel_bounds ((abs_nonneg _).trans hx.1)).2
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hu
  rw [radius,intervalIntegral.integral_symm]
  constructor <;> linarith [abs_nonneg t]

def shape (t : ℝ) := t + Real.smoothTransition (t+2) * (radius t - t)

theorem shape_smooth : ContDiff ℝ ∞ shape :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp
    (contDiff_id.add contDiff_const)).mul (rad_smooth.sub contDiff_id))

theorem shape_right (h : -1 ≤ t) : shape t = radius t := by
  rw [shape,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t+2)]
  ring

theorem shape_fixed (h : 2 ≤ |t|) : shape t = t := by
  rcases le_abs.mp h with h|h
  · rw [shape_right (by linarith),rad_late (by linarith)]
  rw [shape,Real.smoothTransition.zero_of_nonpos (by linarith : t+2 ≤ 0),zero_mul,add_zero]

theorem shape_bound (h : |t| ≤ 2) : |shape t| ≤ 2 := by
  have hn := Real.smoothTransition.nonneg (t+2)
  have hu := Real.smoothTransition.le_one (t+2)
  have hr := rad_bounds h
  obtain ⟨ha,hb⟩ := abs_le.mp h
  rw [shape,abs_le]
  constructor <;> nlinarith [hr.1,hr.2]
end JSPPenrose.BrayHalf.Rounding
