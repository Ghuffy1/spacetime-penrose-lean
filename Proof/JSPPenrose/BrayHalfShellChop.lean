import JSPPenrose.BrayHalfWeightedLayer

/-! Truncating a test function on the selected annulus. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}
variable {X Y C t ρ : ℝ}
open scoped Matrix.Norms.Elementwise
variable {G F : TensorField} {A B ε : ℝ}


def chop (r m : ℝ) (f : SpatialPoint → ℝ) (x : SpatialPoint) :=
  m + zoom truncate r x * (f x - m)

theorem chop_smooth (hf : ContDiff ℝ ∞ f) (r m : ℝ) :
    ContDiff ℝ ∞ (chop r m f) :=
  contDiff_const.add ((smooth_zoom truncate.contDiff r).mul (hf.sub contDiff_const))

theorem chop_one (hr : 0 < r) (hx : ‖x‖ ≤ r*(33/8)) (m : ℝ) (f : SpatialPoint → ℝ) :
    chop r m f x = f x := by
  rw [chop,zoom_one truncate hr hx]
  ring

theorem chop_zero (hr : 0 < r) (hx : r*(35/8) ≤ ‖x‖) (m : ℝ) (f : SpatialPoint → ℝ) :
    chop r m f x = m := by rw [chop,zoom_zero truncate hr hx,zero_mul,add_zero]

theorem zoom_norm (χ : ContDiffBump (0:SpatialPoint)) (r : ℝ) (x : SpatialPoint) :
    ‖zoom χ r x‖ ≤ 1 := by
  rw [zoom,Real.norm_of_nonneg χ.nonneg]
  exact χ.le_one

theorem chop_error (r m : ℝ) (f : SpatialPoint → ℝ) (x : SpatialPoint) :
    (chop r m f x - m)^2 ≤ (f x - m)^2 := by
  rw [chop,add_sub_cancel_left,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by
    simpa only [Real.norm_eq_abs,sq_abs,one_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (zoom_norm truncate r x) 2)

theorem chop_deriv (hf : ContDiff ℝ ∞ f) (hs : Scaled (zoom truncate r) r C x) (m : ℝ) :
    ‖fderiv ℝ (chop r m f) x‖^2 ≤ 2*(‖fderiv ℝ f x‖^2 + (C/r)^2*(f x-m)^2) := by
  have hz := ((smooth_zoom truncate.contDiff r).differentiable (by simp)) x
  have hd := ((hf.sub (contDiff_const (c:=m))).differentiable (by simp)) x
  have hh : ‖fderiv ℝ (chop r m f) x‖ ≤
      ‖fderiv ℝ f x‖ + |f x-m| * (C/r) := by
    unfold chop
    rw [fderiv_const_add, fderiv_fun_mul hz hd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,fderiv_sub_const]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (zoom_norm _ _ _))
      (mul_le_mul_of_nonneg_left hs.first (abs_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  have h := sq_nonneg (‖fderiv ℝ f x‖ - |f x-m| * (C/r))
  rw [add_sq,mul_pow,sq_abs]
  rw [sub_sq,mul_pow,sq_abs] at h
  linarith

theorem chop_energy :
    ∃ D > (0:ℝ), ∀ r > (0:ℝ), ∀ f : SpatialPoint → ℝ, ContDiff ℝ ∞ f →
      ∀ m, energy (side r) (chop r m f) ≤ D * (energy (side r) f + low r f m) := by
  obtain ⟨C,hC,h⟩ := scaled_zoom truncate.contDiff (9/2)
  refine ⟨2+2*C^2,by positivity,fun r hr f hf m => ?_⟩
  have hi := integrable_energy (side_bdd r) hf
  have hj := integrable_osc (side_bdd r) hf.continuous m
  have hk := integrable_energy (side_bdd r) (chop_smooth hf r m)
  calc
    _ ≤ 2 * (energy (side r) f + (C/r)^2 * osc (side r) f m) := by
      rw [energy,energy,osc,← integral_const_mul ((C/r)^2),
        ← integral_add hi (hj.const_mul _),← integral_const_mul]
      apply setIntegral_mono_on hk ((hi.add (hj.const_mul _)).const_mul _) (band_meas _ _)
      exact fun x hx => chop_deriv hf (h r hr x hx.2) m
    _ = 2 * (energy (side r) f + C^2 * low r f m) := by rw [low,div_pow]; ring
    _ ≤ _ := by
      linarith [low_nn r f m,mul_nonneg (sq_nonneg C) (energy_nn (side r) f)]

end JSPPenrose.BrayHalf.Shell
