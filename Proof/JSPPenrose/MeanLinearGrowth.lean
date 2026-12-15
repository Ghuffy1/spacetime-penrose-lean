import JSPPenrose.MeanPowerIntegral
import JSPPenrose.MeanExtension

/-! The integral of a continuous inverse-square little-o error has sublinear growth. -/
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

variable {Q : E → ℝ}

lemma ball_total (hQ : Continuous Q) (r : ℝ) : IntegrableOn Q (ball 0 r) :=
  (hQ.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall

lemma sublinear (hQ : Continuous Q) (hn : ∀ z, 0 ≤ Q z)
    (h : Tendsto (fun z => ‖z‖^2 * Q z) (cocompact E) (𝓝 0)) (R : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → (∫ z in ball 0 (R*t), Q z) ≤ C + ε*t := by
  let L := ∫ z in ball (0:E) R, majorant z
  have hL : 0 ≤ L := integral_nonneg majorant_nonnegative
  let δ := ε / (L+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨a,ha,hh⟩ := beyond (h.eventually_lt_const hd)
  let g := (ball (0:E) a).indicator Q
  have hg : Integrable g := (ball_total hQ a).integrable_indicator measurableSet_ball
  have hng : ∀ z, 0 ≤ g z := fun z => indicator_nonneg (fun y _ => hn y) _
  refine ⟨∫ z, g z,integral_nonneg hng,?_⟩
  intro t ht
  have hd' (z : E) : Q z ≤ g z + δ * majorant z := by
    by_cases hz : z ∈ ball (0:E) a
    · exact (show Q z = g z from (indicator_of_mem hz _).symm).trans_le
        (le_add_of_nonneg_right (mul_nonneg hd.le (majorant_nonnegative _)))
    rw [mem_ball,dist_zero_right,not_lt] at hz
    have hl := hh z hz
    have hp := sq_pos_of_pos (ha.trans_le hz)
    refine le_add_of_nonneg_of_le (hng z) ?_
    rw [majorant,← div_eq_mul_inv,le_div_iff₀ hp,mul_comm]
    exact le_of_lt hl
  have hi := integral_mono (ball_total hQ (R*t))
    ((hg.integrableOn).add ((majorant_integrable (R*t)).const_mul δ)) hd'
  simp only [Pi.add_apply] at hi
  rw [integral_add hg.integrableOn ((majorant_integrable (R*t)).const_mul δ),
    integral_const_mul,majorant_scale R ht] at hi
  refine hi.trans (add_le_add (setIntegral_le_integral hg (Eventually.of_forall hng)) ?_)
  have hx : δ * L ≤ ε := by
    have h1 : δ * (L+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  rw [mul_left_comm,mul_comm ε]
  exact mul_le_mul_of_nonneg_left hx ht.le

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
