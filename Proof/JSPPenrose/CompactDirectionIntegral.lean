import JSPPenrose.SegmentDensity

/-! Integral of a directional derivative of a smooth compactly supported test function. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

theorem compact_ibp {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (i : I) :
    (∫ x, f x * ∂ₑ i g x) = -∫ x, ∂ₑ i f x * g x := by
  have hi {a b : E → ℝ} (ha : Continuous a) (hb : Continuous b) (h : HasCompactSupport b) :
      Integrable (fun x => a x * b x) := by
    refine (ha.mul hb).integrable_of_hasCompactSupport ?_
    exact h.mul_left
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hi (smooth_partial hf i).continuous hg.continuous hc)
    (hi hf.continuous (smooth_partial hg i).continuous (hc.fderiv_apply ℝ (spatialDirection i)))
    (hi hf.continuous hg.continuous hc)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

theorem compact_partial_integral {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i : I) : (∫ x, ∂ₑ i f x) = 0 := by
  simpa using compact_ibp (f := fun _ => (1:ℝ)) contDiff_const hf hc i

theorem partial_coord (i j : I) (x : E) :
    ∂ₑ i (fun y => y j) x = if i = j then 1 else 0 := by
  change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) j) x (spatialDirection i) = _
  rw [ContinuousLinearMap.fderiv]
  change (spatialDirection i) j = _
  simp [spatialDirection,eq_comm]

end JSPPenrose.RestCorrection
