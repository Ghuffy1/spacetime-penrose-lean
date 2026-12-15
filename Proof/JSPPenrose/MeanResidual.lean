import JSPPenrose.MeanCancel
import JSPPenrose.MeanVectorRate
import JSPPenrose.MeanGradient

/-! Smooth representatives with vanishing flux and a quadratic error decaying strictly faster than the inverse squared radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Mean
open Twist SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 105000

local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
local notation "G" => Develop.Form SpatialPoint

variable {x y z v : E} {t r : ℝ}

variable {m : ℝ} {w f : E → ℝ} {V U : E → E} {B : E → G}
  (S : ScalarEnd w V B m)

def defect (f : E → ℝ) (U : E → E) (y : E) : Λ := fderiv ℝ f y - euclidean E (U y)

structure Residual (f : E → ℝ) (U : E → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  vector : Continuous U
  cancel : NormalFlux U 0
  limit : Tendsto f (cocompact E) (𝓝 0)
  error : Tendsto (fun y => ‖y‖^2 * ‖defect f U y‖) (cocompact E) (𝓝 0)

lemma model_limit (m : ℝ) : Tendsto (model m) (cocompact E) (𝓝 1) := by
  have ht : Tendsto (fun y : E => ‖y‖⁻¹) (cocompact E) (𝓝 0) :=
    tendsto_norm_cocompact_atTop.inv_tendsto_atTop
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (ht.const_mul m)
  rw [mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 3] with z hz
  rw [model,RestCorrection.coulomb_value hz]

include S in
lemma residual : ∃ f U, Residual f U ∧ f =ᶠ[cocompact E] w - model m := by
  obtain ⟨W,hW,hw⟩ := global_extension (n := ⊤) S.regular
  obtain ⟨Y,hY',hy⟩ := global_extension (n := 0) (f := V)
    ((neighborhoods S.vector).mono fun y h => contDiffAt_zero.mpr
      ⟨{z | ContinuousAt V z},h,fun _ hz => ContinuousAt.continuousWithinAt hz⟩)
  have hY : Continuous Y := hY'.continuous
  refine ⟨W - model m,Y - force m,⟨hW.sub (model_smooth m),
    hY.sub (force_smooth m).continuous,
    normal_sub (normal_congr S.conserved hy.symm) (force_flux m) hY (force_smooth m).continuous,
    ?_,?_⟩,hw.sub (EventuallyEq.rfl)⟩
  · have h := (S.limit.limit.congr' hw.symm).sub (model_limit m)
    rwa [sub_self] at h
  apply (quadratic_rate S).congr'
  filter_upwards [neighborhoods hw,hy,
    tendsto_norm_cocompact_atTop.eventually_gt_atTop 3] with y he hv ht
  have hh : W =ᶠ[𝓝 y] w := he
  rw [defect,fderiv_sub (hW.differentiable (by simp) _) ((model_smooth m).differentiable
    (by simp) _),hh.fderiv_eq,model_gradient m ht,Pi.sub_apply,hv,map_sub]
  abel_nf

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
