import JSPPenrose.TwistFalloff

/-! A radial derivative estimate with an integrable inverse three-halves power, for arbitrary Banach-space targets. -/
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


lemma half_derivative (hr : 0 < r) (ht : 0 ≤ t) (C : ℝ) :
    HasDerivAt (fun a => 2 * C * ((Real.sqrt r)⁻¹ - (Real.sqrt (r + a))⁻¹))
      (C / ((r + t) * Real.sqrt (r + t))) t := by
  have hp : 0 < r + t := by positivity
  have hh := ((hasDerivAt_id' t).const_add r).sqrt hp.ne'
  have hn := Real.sqrt_pos.2 hp
  convert (((hh.inv hn.ne').const_sub (Real.sqrt r)⁻¹).const_mul (2*C)) using 1
  rw [Real.sq_sqrt hp.le]
  field_simp

lemma barrier {f g : ℝ → G} (hr : 0 < r) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hf : ∀ s ∈ Icc 0 t, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Icc 0 t, ‖g s‖ ≤ C / ((r + s) * Real.sqrt (r + s))) :
    ‖f t - f 0‖ ≤ 2 * C / Real.sqrt r := by
  let B (s : ℝ) := 2 * C * ((Real.sqrt r)⁻¹ - (Real.sqrt (r + s))⁻¹)
  have hB := fun s (hs : 0 ≤ s) => half_derivative hr hs C
  have he : ‖f t - f 0‖ ≤ B t := by
    apply image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun s => f s - f 0) (f' := g)
      (B' := fun s => C / ((r+s)*Real.sqrt (r+s))) (a := 0) (b := t)
      _ _ _ _ _ _ (right_mem_Icc.mpr ht)
    · exact fun s hs => ((hf s hs).continuousAt.sub continuousAt_const).continuousWithinAt
    · exact fun s hs => ((hf s (Ico_subset_Icc_self hs)).sub_const _).hasDerivWithinAt
    · simp [B]
    · exact fun s hs => (hB s hs.1).continuousAt.continuousWithinAt
    · exact fun s hs => (hB s hs.1).hasDerivWithinAt
    exact fun s hs => hg s (Ico_subset_Icc_self hs)
  apply he.trans
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
