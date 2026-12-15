import JSPPenrose.SegmentDerivative

/-! Transport identity along a half segment, including its two endpoints. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace JSPPenrose.RestCorrection.Density
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable (D : Density) (t : ℝ) (y x : E)

theorem speed (h : t ≤ 1/2) : HasDerivAt (fun s => (x,tip s y x))
    ((0:E),stretch t • (tip t y x - x)) t := by
  have d := (hasDerivAt_const t x).prodMk (((stretch_deriv h).smul_const (y-x)).const_add x)
  simpa only [tip,add_sub_cancel_left,smul_smul,pow_two] using d

theorem second_expansion (z : E) :
    fderiv ℝ D.fn (x,z) ((0:E),z-x) =
      ∑ i, (z i - x i) * D.dz i (x,z) := by
  have he : ((0:E),z-x) = ∑ i, (z i - x i) • ((0:E),spatialDirection i) := by
    have h := congrArg (ContinuousLinearMap.inr ℝ E E) (direction_sum (z-x)).symm
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h
  rw [he,map_sum]
  simp only [map_smul,smul_eq_mul,dz,tangent]

theorem kernel_speed (ht : t ≤ 1/2) :
    HasDerivAt (fun s => D.kernel s y x)
      (∑ i, stretch t * ((D.vel i).dz i).kernel t y x) t := by
  have h := ((stretch_deriv ht).fun_pow 3).fun_mul
    ((D.diff (x,tip t y x)).hasFDerivAt.comp_hasDerivAt t (speed t y x ht))
  simp only [Function.comp_def] at h
  unfold kernel
  convert h using 1
  have e : ((0:E),stretch t • (tip t y x - x)) =
      stretch t • ((0:E),tip t y x - x) := by simp
  rw [e,map_smul,smul_eq_mul,D.second_expansion]
  simp only [D.dz_vel,Fin.sum_univ_three]
  norm_num
  ring

theorem push_speed (ht : t ≤ 1/2) :
    HasDerivAt (fun s => D.push s y)
      (∑ i, ∂ₑ i ((D.vel i).push t) y) t := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × E => D.kernel p.1 y p.2) := by
    simpa only [Function.comp_def] using D.kernel_smooth.comp
      (show ContDiff ℝ ∞ (fun p : ℝ × E => ((p.1,y),p.2)) by fun_prop)
  have h := (D.smooth_at_position y).differentiable (by simp) t |>.hasDerivAt
  convert h using 1
  change _ = fderiv ℝ (fun s => ∫ x, D.kernel s y x) t 1
  rw [differentiate_compact_integral (F := fun s => D.kernel s y) hs D.first_support
    (fun s x => D.kernel_zero s y x)]
  calc
    _ = ∑ i, ∫ x, stretch t * ((D.vel i).dz i).kernel t y x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [(D.vel i).push_dz,integral_const_mul]
      rfl
    _ = ∫ x, ∑ i, stretch t * ((D.vel i).dz i).kernel t y x :=
      (integral_finsetSum _ (fun i _ => (((D.vel i).dz i).integrable t y).const_mul _)).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => (D.kernel_speed t y x ht).deriv.symm)

end JSPPenrose.RestCorrection.Density
