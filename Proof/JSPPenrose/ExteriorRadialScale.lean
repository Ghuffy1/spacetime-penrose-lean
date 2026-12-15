import JSPPenrose.EndScaledJets
import JSPPenrose.ExteriorRayLimits

/-! Power weights and rescaling of the metric derivative on an asymptotically flat end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology

def radial (d : ℝ) (x : SpatialPoint) : ℝ := ‖x‖^(-d)

theorem radial_pos (d : ℝ) {x : SpatialPoint} (h : 0 < ‖x‖) :
    0 < radial d x := Real.rpow_pos_of_pos h _

theorem inv_radial (d : ℝ) (x : SpatialPoint) :
    (radial d x)⁻¹ = ‖x‖^d := by rw [radial,Real.rpow_neg (norm_nonneg _),inv_inv]

theorem radial_sq (d : ℝ) (x : SpatialPoint) :
    (radial d x)^2 = radial (2*d) x := by
  unfold radial
  rw [← Real.rpow_mul_natCast (norm_nonneg _)]
  congr 1
  ring

theorem radial_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (radial d) (cocompact SpatialPoint) (𝓝 0) :=
  (tendsto_rpow_neg_atTop hd).comp tendsto_norm_cocompact_atTop

theorem scaled_derivative (g : TensorField) {p d : ℝ}
    (h : TensorDecay 2 p (fun y => g y - 1)) (hd : d < p + 1) :
    Tendsto (fun y => (radial d y)⁻¹ • fderiv ℝ g y) (cocompact SpatialPoint) (𝓝 0) := by
  obtain ⟨C,_,R,hR,bound⟩ := h
  have hlim : Tendsto (fun x : SpatialPoint => C*‖x‖^(-(p+1-d))) (cocompact SpatialPoint) (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hd)).comp tendsto_norm_cocompact_atTop).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with x hx
  have h₁ : ‖fderiv ℝ g x‖ ≤ C*‖x‖^(-(p+1)) := by
    simpa only [norm_iteratedFDeriv_one,fderiv_sub_const,Nat.cast_one] using bound 1 (by decide) x hx
  rw [inv_radial,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine (mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg (norm_nonneg _) d)).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add (hR.trans hx)]
  congr 2
  ring

theorem rescale_down {ι : Type*} {l : Filter ι} {x : ι → SpatialPoint}
    {d c : ℝ} (hc : c < d) (hx : Tendsto x l (cocompact SpatialPoint))
    {f : ι → ℝ} (h : Tendsto (fun i => ‖x i‖^d * f i) l (𝓝 0)) :
    Tendsto (fun i => ‖x i‖^c * f i) l (𝓝 0) := by
  have lim := ((radial_zero (sub_pos.mpr hc)).comp hx).mul h
  rw [zero_mul] at lim
  refine lim.congr' ?_
  filter_upwards [(tendsto_norm_cocompact_atTop.comp hx).eventually_gt_atTop 0] with i hi
  change ‖x i‖^(-(d-c)) * (_ * _) = _
  change 0 < ‖x i‖ at hi
  rw [← mul_assoc,← Real.rpow_add hi,show -(d-c)+d=c by ring]

end JSPPenrose.FixedProfileJet.Exterior
