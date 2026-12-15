import JSPPenrose.AMOuterPunctureChart
import JSPPenrose.RegularizedEnergyCondition
import JSPPenrose.LevelExpansionShift

/-! Simultaneous control of the covector and tangential trace terms by speed times a continuous field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open SmoothInitialData RestCorrection Robinson
variable {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

namespace NullEnd
open Cuts
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

open scoped Matrix.Norms.Elementwise RealInnerProductSpace
variable {c : SmoothCoordinateChart X} {f g : X → ℝ} {p : X} {x y z : SpatialPoint}
    {s t r a : ℝ}
local notation "V" => SpatialPoint
local notation "I₃" => (𝓡∂ 3)
local notation "I₁" => 𝓘(ℝ,ℝ)

namespace Puncture

def penalty (d : SmoothInitialData X) (p : X) :=
  |d.intrinsicTrace d.secondFundamentalForm p| +
    Real.sqrt (d.intrinsicTensorNormSq d.secondFundamentalForm p)

theorem penalty_cont (d : SmoothInitialData X) : Continuous (penalty d) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact ((d.intrinsicTrace_smoothAt (d.tensor_smooth p)).continuousAt.abs).add
    (d.intrinsicTensorNormSq_smoothAt (d.tensor_smooth p)).continuousAt.sqrt

theorem unit_bound (d : SmoothInitialData X) (v : SpatialTangent p)
    (hu : d.metric.inner p v v = 1) :
    |d.secondFundamentalForm p v v| ≤
      Real.sqrt (d.intrinsicTensorNormSq d.secondFundamentalForm p) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  have hv : ‖v‖ ≤ 1 := by
    change inner ℝ v v = 1 at hu
    rw [real_inner_self_eq_norm_sq] at hu
    nlinarith
  have hh := (d.secondFundamentalForm p v).le_opNorm v
  rw [Real.norm_eq_abs] at hh
  exact (hh.trans (mul_le_of_le_one_right (norm_nonneg _) hv)).trans
    ((MetricContraction.norm_apply_le_sqrt_normSq _ _).trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hv))

theorem small_cost (d : SmoothInitialData X) (hg : C∞ g) (hp : spd d g p = 0) :
    ∀ᶠ q in 𝓝 p, spd d g q * penalty d q ≤ 1/10 := by
  have hs : Continuous (spd d g) := d.defining_gradient_norm_continuous g hg
  exact (hs.mul (penalty_cont d)).continuousAt.eventually
    (ge_mem_nhds (show spd d g p * penalty d p < 1/10 by rw [hp]; norm_num))

theorem covector_cost (h : spd d g p * penalty d p ≤ 1/10) :
    d.covectorNorm p (d.secondFundamentalForm p (d.gradient g p)) ≤ 1/10 := by
  apply (d.covectorNorm_tensor_gradient_le _ _ _).trans
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _))
    (d.tangentNorm_nonneg _ _)).trans h

theorem tensor_cost (h : spd d g p * penalty d p ≤ 1/10) (hr : ∂₃ g p ≠ 0) :
    spd d g p * d.levelTensorTrace g p ≤ 1/10 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (d.tangentNorm_nonneg _ _)) h
  unfold levelTensorTrace penalty
  exact (le_abs_self _).trans ((abs_sub _ _).trans
    (add_le_add le_rfl (unit_bound d _ (d.unitGradient_unit hr))))

theorem expansion (h : spd d g p * penalty d p ≤ 1/10) (hr : ∂₃ g p ≠ 0)
    (hl : d.laplacian g p ≤ 61/10)
    (hh : 19/10 ≤ d.hessianTensor g p (d.unitGradient g p) (d.unitGradient g p)) :
    spd d g p * (d.levelMeanCurvature g p +
       HorizonSign.future.factor * d.levelTensorTrace g p) ≤ 43/10 := by
  have he := tensor_cost h hr
  rw [HorizonSign.factor,one_mul,mul_add,levelMeanCurvature,
    mul_div_cancel₀ _ (d.gradient_norm_pos hr).ne']
  linarith

end Puncture

end NullEnd
end JSPPenrose.FixedProfileJet.ExhaustionData
