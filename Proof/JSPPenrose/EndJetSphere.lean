import JSPPenrose.EndJetCone

/-! A maximum on each sphere converts the angular estimate into a pointwise derivative bound in terms of the field alone. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.EndJet
open SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 155000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
variable {x y z v w : E} {r t s ε A C : ℝ}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : E → P}


namespace Window
variable (H : Window F r ε)
include H


lemma scaled (hx : r ≤ ‖x‖) (he : ε ≤ 1 / 16384)
    (ha : ∀ z, ‖z‖ = ‖x‖ → ‖F z‖ ≤ A) :
    ‖D F x‖ ≤ 704 * ε * A / scale ‖x‖ := by
  have hp := H.positive hx
  have hp' := Real.sqrt_pos.mpr hp
  have hc : IsCompact {z : E | ‖z‖ = ‖x‖} := by
    simpa only [Metric.sphere,dist_zero_right] using isCompact_sphere (0:E) ‖x‖
  have hr : ContinuousOn (size F) {z : E | ‖z‖ = ‖x‖} :=
    fun z hz => (H.size_cont (hx.trans_eq (show ‖z‖ = ‖x‖ from hz).symm)).continuousWithinAt
  obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn ⟨x,rfl⟩ hr
  change ‖y‖ = ‖x‖ at hy
  have ht : ε ≤ 1 / 32 := he.trans (by norm_num)
  have hs := H.slope (hx.trans_eq hy.symm) ht (size_nonneg F y)
    (fun z hz => hmax (hz.trans hy))
  rw [hy] at hs
  have hhalf : ‖D F y‖ ≤ 1 / 2 * size F y := by
    refine hs.trans ((div_le_self (by have := size_nonneg F y; have := H.small; positivity)
      (Real.one_le_sqrt.mpr (H.radius.trans hx))).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith only [he]) (size_nonneg F y)
  have hy' : size F y ≤ 2 * A / ‖x‖ := by
    have hv : size F y = ‖F y‖ / ‖x‖ + ‖D F y‖ := by rw [size,hy]
    rw [mul_div_assoc]
    linarith only [hv,hhalf,div_le_div_of_nonneg_right (ha y hy) hp.le]
  have hs' := H.slope hx ht (size_nonneg F y) (fun z hz => hmax hz)
  refine hs'.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy' (by have := H.small; positivity)) hp'.le).trans_eq ?_)
  rw [scale]
  ring

end Window
end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
