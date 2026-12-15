import JSPPenrose.ExteriorGradientOperator

/-! A smooth coordinate whose normal restriction is minus time plus a constant has nonzero gradient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
theorem seam_transverse {φ : SpatialPoint → ℝ} {y : SpatialPoint}
    (hφ : DifferentiableAt ℝ φ y) {g : ℝ → SpatialPoint} (hg : DifferentiableAt ℝ g (-1))
    (he : g (-1) = y) (hc : φ ∘ g =ᶠ[𝓝 (-1)] (fun t : ℝ => -1-t)) :
    grad φ y ≠ 0 := by
  intro hz
  have h := norm_fderiv_le_grad φ y
  rw [hz,norm_zero,mul_zero] at h
  have hd := (norm_le_zero_iff.mp h)
  have h₁ : HasDerivAt (φ ∘ g) (fderiv ℝ φ y (deriv g (-1))) (-1) :=
    (show HasFDerivAt φ (fderiv ℝ φ y) (g (-1)) by rw [he]; exact hφ.hasFDerivAt).comp_hasDerivAt
      (-1) hg.hasDerivAt
  have h₂ := (hasDerivAt_id' (-1:ℝ)).const_sub (-1)
  have hu := h₁.unique (h₂.congr_of_eventuallyEq hc)
  rw [hd] at hu
  norm_num at hu

end JSPPenrose.FixedProfileJet.ExhaustionData
