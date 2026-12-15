import JSPPenrose.ExteriorContactTrace

/-! A concave radial modulus on the twice-radius interval and the resulting trace bound. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

def slopeProfile (l R t : ℝ) := l*R*t - l/5 * t^2

theorem slope_deriv (l R t : ℝ) : deriv (slopeProfile l R) t = l*R - 2*l/5*t := by
  have h := (((hasDerivAt_id' t).const_mul (l*R)).sub
    (((hasDerivAt_id' t).pow 2).const_mul (l/5))).deriv
  unfold slopeProfile
  refine h.trans ?_
  ring

theorem slope_second (l R t : ℝ) :
    fderiv ℝ (fderiv ℝ (slopeProfile l R)) t 1 1 = -(2*l/5) := by
  have h : iteratedDeriv 2 (slopeProfile l R) t = -(2*l/5) := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,funext (slope_deriv l R)]
    refine ((hasDerivAt_const t (l*R)).sub ((hasDerivAt_id' t).const_mul (2*l/5))).deriv.trans ?_
    ring
  simpa only [iteratedDeriv_eq_iteratedFDeriv,iteratedFDeriv_two_apply] using h

theorem slope_nonneg {l R t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) (hu : t ≤ 2*R) :
    0 ≤ slopeProfile l R t := by
  unfold slopeProfile
  nlinarith only [mul_nonneg (mul_nonneg hl ht) (show 0 ≤ 5*R-t by linarith only [ht,hu])]

theorem slope_diag {l R r : ℝ} (hl : 0 ≤ l) (hr : 0 < r) (hu : r ≤ 2*R)
    (e v : SpatialPoint) :
    -(2*l/5) * ⟪e,v⟫^2 + ((l*R - 2*l/5*r)/r)*(‖v‖^2-⟪e,v⟫^2) ≤
      l*R/r * ‖v‖^2 := by
  have hq : 0 ≤ l*R-2*l/5*r := by
    nlinarith only [mul_nonneg hl (show 0 ≤ 5*R-2*r by linarith only [hr,hu])]
  have hk : (l*R-2*l/5*r)/r ≤ l*R/r :=
    div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hr.le
  linarith only [mul_nonneg (show 0 ≤ 2*l/5 by positivity) (sq_nonneg ⟪e,v⟫),
    mul_nonneg (div_nonneg hq hr.le) (sq_nonneg ⟪e,v⟫),
    mul_le_mul_of_nonneg_right hk (sq_nonneg ‖v‖)]

theorem slope_trace {l R : ℝ} {x y : SpatialPoint} {f g : SpatialPoint → ℝ}
    {A B : CovariantTensor} (hl : 0 ≤ l) (hR : 0 < R) (hne : x ≠ y) (hu : ‖x-y‖ ≤ 2*R)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g y)
    (ha : ∀ i j, |(A-1) i j| ≤ 1/1000) (hb : ∀ i j, |(A-B) i j| ≤ ‖x-y‖/(1000*R))
    (hm : IsLocalMax (fun p : SpatialPoint × SpatialPoint =>
        f p.1 - g p.2 - slopeProfile l R ‖p.1-p.2‖) (x,y)) :
    contract A (secondForm f x) - contract B (secondForm g y) ≤ -(l/20) := by
  have hr : 0 < ‖x-y‖ := norm_sub_pos_iff.mpr hne
  let e := direction (x-y)
  have he : ‖e‖ = 1 := direction_norm hr
  have hc : ContDiffAt ℝ 2 (slopeProfile l R) ‖x-y‖ := by unfold slopeProfile; fun_prop
  have h := two_function_contact hne hf hg hc hm
  simp only [slope_second,slope_deriv,← show e = direction (x-y) from rfl] at h
  refine trace_contact (e:=e) (k:=l*R/‖x-y‖) hl (by positivity) he
    (hf.isSymmSndFDerivAt (by simp)) (hg.isSymmSndFDerivAt (by simp)) ha hb ?_ ?_ ?_ ?_ ?_ ?_
  · rw [div_le_iff₀ (by positivity : 0 < 1000*R)]
    linarith only [hu]
  · field_simp
  · intro v
    have hv := h v 0
    simp only [sub_zero,map_zero] at hv
    exact hv.trans (slope_diag hl hr hu e v)
  · intro v
    have hv := h 0 v
    simp only [zero_sub,map_zero] at hv
    simpa only [norm_neg] using hv.trans (slope_diag hl hr hu e (-v))
  · intro v
    simpa using h v v
  · have h₁ := h e 0
    have h₂ := h 0 e
    simp only [sub_zero,zero_sub,map_zero,inner_neg_right,neg_sq,norm_neg,
      real_inner_self_eq_norm_sq,he,one_pow,sub_self,mul_zero,add_zero,mul_one] at h₁ h₂
    linarith only [h₁,h₂]

end JSPPenrose.FixedProfileJet.Exterior
