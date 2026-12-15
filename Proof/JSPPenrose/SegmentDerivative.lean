import JSPPenrose.SegmentPush
import JSPPenrose.CompactDirectionIntegral

/-! Transfer of spatial derivatives to either endpoint. The first endpoint identity uses compact integration by parts. -/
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

theorem pair_y :
    HasFDerivAt (fun w => (x,tip t w x))
      ((0 : E →L[ℝ] E).prod (stretch t • ContinuousLinearMap.id ℝ E)) y := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) x y).prodMk
    ((((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul (stretch t)).const_add x)
  simpa only [tip,id_eq,Pi.smul_apply] using h

theorem pair_x :
    HasFDerivAt (fun w => (w,tip t y w))
      ((ContinuousLinearMap.id ℝ E).prod
        (ContinuousLinearMap.id ℝ E + stretch t • -ContinuousLinearMap.id ℝ E)) x := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) x).add
      (((hasFDerivAt_id (𝕜 := ℝ) x).const_sub y).const_smul (stretch t)))
  simpa only [tip,id_eq,Pi.add_apply,Pi.smul_apply] using h

theorem kernel_y (i : I) :
    ∂ₑ i (fun w => D.kernel t w x) y = stretch t * (D.dz i).kernel t y x := by
  have hd := (((D.diff (x,tip t y x)).hasFDerivAt.comp y (pair_y t y x)).const_mul (stretch t^3))
  simp only [Function.comp_def] at hd
  unfold partialDerivative kernel
  rw [hd.fderiv]
  have e : ((0:E),stretch t • spatialDirection i) =
      stretch t • ((0:E),spatialDirection i) := by simp
  simp only [smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply,zero_apply,ContinuousLinearMap.id_apply,
    e,map_smul,smul_eq_mul,dz,tangent]
  ring

theorem kernel_x (i : I) :
    ∂ₑ i (D.kernel t y) x = (D.dx i).kernel t y x +
      (1-stretch t) * (D.dz i).kernel t y x := by
  have hd := (((D.diff (x,tip t y x)).hasFDerivAt.comp x (pair_x t y x)).const_mul (stretch t^3))
  simp only [Function.comp_def] at hd
  unfold partialDerivative kernel
  rw [hd.fderiv]
  have e : (spatialDirection i,spatialDirection i + stretch t • -spatialDirection i) =
      (spatialDirection i,(0:E)) + (1-stretch t) • ((0:E),spatialDirection i) := by
    ext <;> simp
    ring
  simp only [smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply,neg_apply,add_apply,
    ContinuousLinearMap.id_apply,e,map_add,map_smul,smul_eq_mul,dx,dz,tangent]
  ring

theorem push_dz (i : I) :
    ∂ₑ i (D.push t) y = stretch t * (D.dz i).push t y := by
  have hs : ContDiff ℝ ∞ (fun p : E × E => D.kernel t p.1 p.2) := by
    simpa only [Function.comp_def] using D.kernel_smooth.comp
      (show ContDiff ℝ ∞ (fun p : E × E => ((t,p.1),p.2)) by fun_prop)
  unfold partialDerivative push
  rw [differentiate_compact_integral (F := fun w => D.kernel t w) hs D.first_support
    (fun w x => D.kernel_zero t w x),← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (fun x => D.kernel_y t y x i))

theorem push_dx (i : I) (ht : t ≤ 1/2) :
    t * ∂ₑ i (D.push t) y = (D.dx i).push t y := by
  have h := compact_partial_integral (D.kernel_test t y) (D.kernel_compact t y) i
  simp_rw [D.kernel_x t y] at h
  rw [integral_add ((D.dx i).integrable t y) (((D.dz i).integrable t y).const_mul _),
    integral_const_mul] at h
  change (D.dx i).push t y + (1-stretch t) * (D.dz i).push t y = 0 at h
  rw [D.push_dz]
  linear_combination -h - ((D.dz i).push t y) * stretch_prod ht

end JSPPenrose.RestCorrection.Density
