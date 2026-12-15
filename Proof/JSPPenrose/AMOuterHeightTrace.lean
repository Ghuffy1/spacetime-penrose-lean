import JSPPenrose.AMOuterGradInterior

/-! Parallel energy gradient cancels the apparent large derivative of the tangential tensor trace. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Gradient
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u f g χ : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M}
open SmoothInitialData

variable {C β z : ℝ}

theorem axial_parallel (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u)
    (hβ : D.gradient (D.gradientEnergy u) p = β • D.gradient u p) :
    axial D u p = β * (D.jangWeight u p ^ 2 - 1) := by
  rw [axial_pair D hu, hβ, map_smul, _root_.smul_apply,smul_eq_mul,← D.tangentNorm_sq,
    weight_sq, add_sub_cancel_left]

theorem trace_parallel (hc : p ∈ c.chart.source)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u)
    (hβ : D.gradient (D.gradientEnergy u) p = β • D.gradient u p) :
    D.jangWeight u p ^ 2 * mvfderiv (I := 𝓡∂ 3)
        (D.jangTensorTrace D.secondFundamentalForm u) p (D.gradient u p) =
      D.jangWeight u p ^ 2 * mvfderiv (I := 𝓡∂ 3)
          (D.intrinsicTrace D.secondFundamentalForm) p (D.gradient u p) -
      D.secondFundamentalDerivative p (D.gradient u p) (D.gradient u p) (D.gradient u p) -
      2 * β * (D.intrinsicTrace D.secondFundamentalForm p -
        D.jangTensorTrace D.secondFundamentalForm u p) := by
  rw [trace_deriv hc D hu,hβ,axial_parallel hu hβ]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul,jangTensorTrace,sub_sub_cancel]
  have hw := D.jangWeight_pos u p
  field_simp
  ring

theorem Bounds.parallel_lower (hc : p ∈ c.chart.source) (hb : Bounds D χ C p)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u)
    (hβ : D.gradient (D.gradientEnergy u) p = β • D.gradient u p) :
    -(2 * C * D.jangWeight u p ^ 2 + 2 * C * |β|) ≤
      D.jangWeight u p * mvfderiv (I := 𝓡∂ 3)
          (D.jangTensorTrace D.secondFundamentalForm u) p (D.gradient u p) := by
  let U := D.gradient u p
  let W := D.jangWeight u p
  have hC := hb.pos
  have hW : 0 < W := D.jangWeight_pos u p
  have hU := D.tangentNorm_nonneg p U
  have hlu : D.tangentNorm p U ≤ W := weight_ge D u p
  have h0 := (abs_le.mp (hb.dtrace U)).1
  have h1 := (abs_le.mp (hb.dform U)).2
  have hx := mul_le_mul_of_nonneg_left (hb.K_offset u) (abs_nonneg β)
  rw [← abs_mul] at hx
  have h2 := (abs_le.mp hx).2
  apply (mul_le_mul_iff_right₀ hW).mp
  have hlt := mul_le_mul_of_nonneg_left h0 (sq_nonneg W)
  have hl1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU hlu 3) hC.le
  have hl2 := mul_le_mul_of_nonneg_left hlu (mul_nonneg hC.le (sq_nonneg W))
  have hl3 := mul_le_mul_of_nonneg_left (weight_one D u p) (mul_nonneg hC.le (abs_nonneg β))
  dsimp only [U,W] at *
  linarith only [trace_parallel hc hu hβ,hlt,h1,h2,hl1,hl2,hl3]

end JSPPenrose.AMOuter.Gradient
