import JSPPenrose.FarFieldPolar

/-! The first order decay of the momentum tensor at rate two. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
local notation "𝓕" => cocompact SpatialPoint
variable {x y z p v : E} {L t r c : ℝ}


namespace FarField
open Asymptotics EndJet
open scoped Matrix.Norms.Elementwise
variable {u w : E} {i j k : SpatialIndex}
local notation "F" => Mean.force 1
local notation "I₃" => SpatialIndex
local notation "ℯ" => spatialDirection

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {g : E → G}

lemma linear_decay (L : G →L[ℝ] H) (hs : ∀ᶠ z in 𝓕, DifferentiableAt ℝ g z)
    (hd : DerivativeDecay 1 r g) : DerivativeDecay 1 r (L ∘ g) := by
  obtain ⟨C,hC,R,hR,hb⟩ := hd
  obtain ⟨S,_,he⟩ := ((eventually_gt_atTop 0).and (far _ hs)).exists
  refine ⟨(‖L‖+1)*C,by positivity,max R S,lt_max_of_lt_left hR,?_⟩
  intro n hn z hz
  have hm := hb n hn z ((le_max_left _ _).trans_lt hz)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul (le_add_of_nonneg_right (zero_le_one : (0:ℝ) ≤ 1)) hm
    (norm_nonneg _) (by positivity))
  interval_cases n
  · rw [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero]
    exact L.le_opNorm _
  rw [norm_iteratedFDeriv_one,norm_iteratedFDeriv_one,fderiv_comp z L.differentiableAt
    (he z ((le_max_right _ _).trans hz.le)),L.fderiv]
  exact opNorm_comp_le _ _

lemma polar_decay (p : E) : DerivativeDecay 1 2 (polar p) :=
  linear_decay (bank p) (Eventually.of_forall ((Mean.force_smooth 1).differentiable (by simp)))
    force_decay

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
