import JSPPenrose.RadialFluxIdentity
import JSPPenrose.ExhaustionTestPullback

/-! A radial taper and the nonnegative unit mass density obtained by differentiating it. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace JSPPenrose.FluxCutoff
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def taper (R d t : ℝ) := 1 - Real.smoothTransition ((t-R)/d)

def kernel (R d t : ℝ) := -deriv (taper R d) t

theorem taper_range (R d t : ℝ) : taper R d t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem taper_smooth (R d : ℝ) : ContDiff ℝ (⊤:ℕ∞) (taper R d) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

variable {R d t : ℝ}

theorem taper_inner (hd : 0 < d) (ht : t ≤ R) : taper R d t = 1 := by
  rw [taper,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le),sub_zero]

theorem taper_outer (hd : 0 < d) (ht : R+d ≤ t) : taper R d t = 0 := by
  rw [taper,Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith)),sub_self]

theorem smooth_radial (hR : 0 < R) (hd : 0 < d) :
    ContDiff ℝ (⊤:ℕ∞) (radialTest (taper R d)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x = 0
  · subst x
    apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0:SpatialPoint) hR] with y hy
    exact taper_inner hd (by simpa using (mem_ball.mp hy).le)
  exact (taper_smooth R d).contDiffAt.comp x (contDiffAt_norm ℝ h)

theorem kernel_continuous (R d : ℝ) : Continuous (kernel R d) :=
  ((taper_smooth R d).continuous_deriv (by simp)).neg

theorem kernel_nonneg (hd : 0 < d) (R t : ℝ) : 0 ≤ kernel R d t := by
  have h : Antitone (taper R d) := fun _ _ hab => sub_le_sub_left
    (Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right hab _) hd.le)) _
  exact neg_nonneg.mpr h.deriv_nonpos

theorem kernel_out (hd : 0 < d) (ht : t ∉ Icc R (R+d)) : kernel R d t = 0 := by
  obtain h|h : t < R ∨ R+d < t := by
    rw [mem_Icc] at ht
    exact (not_and_or.mp ht).imp lt_of_not_ge lt_of_not_ge
  · have he : taper R d =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [gt_mem_nhds h] with y hy using taper_inner hd hy.le
    simp [kernel,he.deriv_eq]
  have he : taper R d =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [lt_mem_nhds h] with y hy using taper_outer hd hy.le
  simp [kernel,he.deriv_eq]

theorem kernel_mass (hd : 0 < d) (R : ℝ) :
    (∫ t in Icc R (R+d), kernel R d t) = 1 := by
  have h := taper_smooth R d
  unfold kernel
  rw [integral_neg,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_deriv_eq_sub (fun t _ => h.differentiable (by simp) t)
      ((h.continuous_deriv (by simp)).intervalIntegrable _ _),
    taper_outer hd le_rfl,taper_inner hd le_rfl]
  norm_num

end JSPPenrose.FluxCutoff
