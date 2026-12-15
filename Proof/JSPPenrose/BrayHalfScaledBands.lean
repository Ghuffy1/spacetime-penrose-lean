import JSPPenrose.BrayHalfBallChain

/-! Uniform estimates on all homothetic copies of a fixed annulus. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}

open scoped Pointwise

def band (a b : ℝ) := {x : SpatialPoint | a < ‖x‖ ∧ ‖x‖ ≤ b}

theorem band_mono (h : a ≤ b) (j : c ≤ d) : band b c ⊆ band a d :=
  fun _ hx => ⟨h.trans_lt hx.1,hx.2.trans j⟩

theorem band_bdd (a b : ℝ) : Bornology.IsBounded (band a b) :=
  (isCompact_norm_band a b).isBounded.subset fun _ hx => ⟨hx.1.le,hx.2⟩

theorem band_meas (a b : ℝ) : MeasurableSet (band a b) :=
  (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet

theorem band_pos (ha : 0 ≤ a) (hab : a < b) : 0 < volume.real (band a b) := by
  obtain ⟨t,hat,htb⟩ := exists_between hab
  obtain ⟨x,hx⟩ := exists_norm_eq SpatialPoint (ha.trans hat.le)
  let W := {x : SpatialPoint | a < ‖x‖ ∧ ‖x‖ < b}
  have hW : W ⊆ band a b := fun _ hy => ⟨hy.1,hy.2.le⟩
  have ho : IsOpen W := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hp := ho.measure_pos volume (show W.Nonempty from
    ⟨x,by simp only [W,mem_ofPred,hx,hat,htb,and_self]⟩)
  exact ENNReal.toReal_pos (hp.trans_le (measure_mono hW)).ne'
    ((measure_mono subset_closure).trans_lt (band_bdd a b).isCompact_closure.measure_lt_top).ne

theorem smul_band (hR : 0 < R) :
    R • band a b = band (R*a) (R*b) := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hR.ne']
  simp only [band,mem_ofPred,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),
    lt_inv_mul_iff₀ hR,inv_mul_le_iff₀ hR]

theorem scale_int (hR : 0 < R) (f : SpatialPoint → ℝ) (a b : ℝ) :
    (∫ x in band a b, f (R • x)) = (R^3)⁻¹ * ∫ x in band (R*a) (R*b), f x := by
  rw [Measure.setIntegral_comp_smul_of_pos volume _ _ hR,smul_band hR]
  simp only [SpatialPoint,SpatialIndex,finrank_euclideanSpace_fin,smul_eq_mul]

theorem scale_vol (hR : 0 < R) :
    volume.real (band (R*a) (R*b)) = R^3 * volume.real (band a b) := by
  have h := scale_int hR (fun _ => 1) a b
  simp only [setIntegral_const,smul_eq_mul,mul_one] at h
  rw [h,mul_inv_cancel_left₀ (by positivity : R^3 ≠ 0)]

theorem scale_osc (hR : 0 < R) (f : SpatialPoint → ℝ) (m : ℝ) :
    osc (band a b) (fun x => f (R • x)) m = (R^3)⁻¹ * osc (band (R*a) (R*b)) f m :=
  scale_int hR (fun y => (f y-m)^2) a b

theorem scale_energy (hR : 0 < R) (hf : ContDiff ℝ ∞ f) :
    energy (band a b) (fun x => f (R • x)) = R^2 * ((R^3)⁻¹ *
      energy (band (R*a) (R*b)) f) := by
  have hderiv (x : SpatialPoint) :
      fderiv ℝ (fun x => f (R • x)) x = R • fderiv ℝ f (R • x) := by
    have houter := ((hf.differentiable (by simp)) (R • x)).hasFDerivAt
    have hinner : HasFDerivAt (fun y => R • y) (R • ContinuousLinearMap.id ℝ SpatialPoint) x :=
      (hasFDerivAt_id x).const_smul R
    refine (houter.comp x hinner).fderiv.trans ?_
    ext v
    simp
  unfold energy
  simp_rw [hderiv,norm_smul,Real.norm_eq_abs,abs_of_pos hR,mul_pow]
  rw [integral_const_mul,scale_int hR (fun y => ‖fderiv ℝ f y‖^2) a b]

end JSPPenrose.BrayHalf.Shell
