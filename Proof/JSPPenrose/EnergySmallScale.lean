import JSPPenrose.ScaledEnergy

/-! Quantitative smallness from the quadratic energy estimate, with no compactness assumption on the parameter or coefficients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

theorem small_of_scaled_energy {c C D b : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : 0 < b) :
    ∃ η > (0:ℝ), ∀ t x : ℝ, |t| < η → c*x^2 ≤ |t| * (C + D*x) → x^2 < b := by
  let W := 1+C+D
  have hW : 0 < W := by unfold W;positivity
  refine ⟨min (c/(2*W)) (c*b/(2*W)),lt_min (by positivity) (by positivity),?_⟩
  intro t x ht h
  have h₁ := (lt_div_iff₀ (by positivity : 0 < 2*W)).mp (lt_min_iff.mp ht).1
  have h₂ := (lt_div_iff₀ (by positivity : 0 < 2*W)).mp (lt_min_iff.mp ht).2
  have h₃ : C + D*x ≤ W + W*x^2 := by
    unfold W
    have hx : x ≤ 1+x^2 := by nlinarith [sq_nonneg (x-1)]
    nlinarith only [mul_le_mul_of_nonneg_left hx hD,mul_nonneg hC (sq_nonneg x),sq_nonneg x]
  have h₄ := h.trans (mul_le_mul_of_nonneg_left h₃ (abs_nonneg t))
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only [h₄,h₂,mul_le_mul_of_nonneg_right h₁.le (sq_nonneg x)]

end JSPPenrose.CompactFlatHessian
