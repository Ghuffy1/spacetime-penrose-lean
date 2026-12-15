import JSPPenrose.BrayHalfPortal

/-! A smooth convex radius, constant on the core, equal to the Euclidean
radius near infinity, with slope between zero and one. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold.Cylindrical
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
open SmoothPositivePartApproximation

variable {r t s : ℝ}


def radius (r t : ℝ) := t + approximation 0 r (4*r-t)

theorem radius_smooth (r : ℝ) : ContDiff ℝ ∞ (radius r) :=
  contDiff_id.add ((approximation_contDiff 0 r).comp (contDiff_const.sub contDiff_id))

theorem radius_deriv (r t : ℝ) : deriv (radius r) t = 1 - slope 0 r (4*r-t) := by
  have h := (hasDerivAt_id' t).add ((approximation_hasDerivAt 0 r (4*r-t)).comp t
    ((hasDerivAt_id' t).const_sub (4*r)))
  simpa only [mul_neg,mul_one,← sub_eq_add_neg] using! h.deriv

theorem radius_lower (hr : 0 < r) (t : ℝ) : 3*r ≤ radius r t := by
  unfold radius
  linarith only [positivePart_sub_width_le_approximation (level:=0) hr (4*r-t),
    le_max_left (4*r-t-0) 0]

theorem radius_pos (hr : 0 < r) (t : ℝ) : 0 < radius r t :=
  (by linarith : 0 < 3*r).trans_le (radius_lower hr t)

theorem radius_ge (hr : 0 < r) (t : ℝ) : t ≤ radius r t :=
  le_add_of_nonneg_right (approximation_nonneg hr _)

theorem radius_upper (hr : 0 < r) (t : ℝ) : radius r t ≤ max t (4*r) := by
  have hh := approximation_le_positivePart (level:=0) hr (4*r-t)
  unfold radius
  rcases le_total t (4*r) with h|h
  · rw [max_eq_left (by linarith : 0 ≤ 4*r-t-0)] at hh
    rw [max_eq_right h]
    linarith
  rw [max_eq_right (by linarith : 4*r-t-0 ≤ 0)] at hh
  rw [max_eq_left h]
  linarith

theorem radius_linear (hr : 0 < r) (ht : 4*r ≤ t) : radius r t = t := by
  rw [radius,approximation_zero_of_le hr (by linarith : 4*r-t ≤ 0),add_zero]

theorem radius_flat (hr : 0 < r) (ht : t < 3*r) : radius r t = radius r 0 := by
  have he : EqOn (radius r) (fun _ => radius r 0) (Iio (3*r)) := by
    refine isOpen_Iio.eqOn_of_deriv_eq isPreconnected_Iio
      ((radius_smooth r).differentiable (by simp)).differentiableOn
      (differentiableOn_const _) ?_ (show 0 ∈ Iio (3*r) by rw [mem_Iio]; linarith) rfl
    intro s hs
    rw [radius_deriv,deriv_const,slope_one_of_add_le hr
      (show 0+r ≤ 4*r-s by rw [mem_Iio] at hs; linarith),sub_self]
  exact he ht

theorem slope_bounds (r t : ℝ) : deriv (radius r) t ∈ Icc (0:ℝ) 1 := by
  rw [radius_deriv]
  exact ⟨sub_nonneg.mpr (slope_le_one _ _ _),sub_le_self _ (slope_nonneg _ _ _)⟩

theorem convex (hr : 0 < r) (t : ℝ) : 0 ≤ deriv (deriv (radius r)) t := by
  apply Monotone.deriv_nonneg
  intro x y hxy
  rw [radius_deriv,radius_deriv]
  exact sub_le_sub_left (Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right (sub_le_sub_left hxy _) _) hr.le)) _

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold.Cylindrical
