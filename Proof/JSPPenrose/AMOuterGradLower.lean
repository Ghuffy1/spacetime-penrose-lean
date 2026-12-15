import JSPPenrose.AMOuterGradBackground

/-! Pointwise lower bound from Bochner and cancellation of all axial Hessian losses. -/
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

variable {C : ℝ}

private theorem energy_algebra {W P V h A d z ν F R q : ℝ}
    (hW : 0 < W) (hν : 0 ≤ ν) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hR : -C * W ^ 2 ≤ R) (hF : |F| ≤ 3 * C)
    (ha : |h| ≤ W * V) (hA : h ^ 2 ≤ A * W ^ 4)
    (hd : -(2 * C * W ^ 2 + 4 * C * V) ≤ W * d)
    (he : z = (1 + ν * W) * (A + R) + W * (d + P * q) +
        F * h / ((1 + ν * W) * W) + V ^ 2 / W ^ 2 -
        (2 + ν * W / (1 + ν * W)) * h ^ 2 / W ^ 4) :
    P * W * q - 10 * C * ((1 + ν * W) * W ^ 2 + V) ≤ z := by
  have hp : 0 < 1 + ν * W := by positivity
  have h1 : h ^ 2 / W ^ 4 ≤ A := (div_le_iff₀ (by positivity)).mpr hA
  have h2 : h ^ 2 / W ^ 4 ≤ V ^ 2 / W ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs, mul_pow] at hh
    field_simp
    linarith only [hh]
  have h3 : ν * W / (1 + ν * W) ≤ ν * W := by
    rw [div_le_iff₀ hp]
    linarith only [sq_nonneg (ν * W)]
  have h4 : -(3 * C * V) ≤ F * h / ((1 + ν * W) * W) := by
    rw [le_div_iff₀ (by positivity)]
    have hj : |F * h| ≤ 3 * C * (W * V) := by
      rw [abs_mul]
      exact mul_le_mul hF ha (abs_nonneg _) (by positivity)
    linarith only [(abs_le.mp hj).1, show 0 ≤ C * V * ν * W ^ 2 by positivity]
  rw [he, mul_div_assoc (2 + ν * W / (1 + ν * W))]
  linarith only [mul_le_mul_of_nonneg_left h1 hp.le, h2,
    mul_le_mul_of_nonneg_right h3 (show 0 ≤ h ^ 2 / W ^ 4 by positivity), h4, hd,
    mul_le_mul_of_nonneg_left hR hp.le,
    show 0 ≤ C * W ^ 2 by positivity, show 0 ≤ C * ν * W ^ 3 by positivity,
    mul_nonneg hC hV]

theorem Bounds.K_offset (hb : Bounds D χ C p) (u : M → ℝ) :
    |D.intrinsicTrace D.secondFundamentalForm p -
      D.jangTensorTrace D.secondFundamentalForm u p| ≤ C := by
  have hC := hb.pos
  have hw := D.jangWeight_pos u p
  have hs := D.tangentNorm_nonneg p (D.gradient u p)
  simp only [jangTensorTrace, sub_sub_cancel, abs_div, abs_of_pos (sq_pos_of_pos hw)]
  rw [div_le_iff₀ (by positivity), weight_sq]
  linarith only [hC, hb.form (D.gradient u p) (D.gradient u p)]

theorem Bounds.force_bound (hb : Bounds D χ C p) (hm : |m * u p| ≤ C) :
    |forcing D u m p| ≤ 3 * C := by
  apply abs_le.mpr
  unfold forcing
  have h := abs_le.mp (hb.K_offset u)
  have ht := abs_le.mp hb.trace
  have hu := abs_le.mp hm
  constructor <;> linarith only [h.1, h.2, ht.1, ht.2, hu.1, hu.2]

theorem Bounds.trace_lower (hc : p ∈ c.chart.source) (hb : Bounds D χ C p)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) :
    -(2 * C * D.jangWeight u p ^ 2 +
      4 * C * D.tangentNorm p (D.gradient (D.gradientEnergy u) p)) ≤
        D.jangWeight u p * mvfderiv (I := 𝓡∂ 3)
          (D.jangTensorTrace D.secondFundamentalForm u) p (D.gradient u p) := by
  let U := D.gradient u p
  let V := D.gradient (D.gradientEnergy u) p
  let W := D.jangWeight u p
  have hC := hb.pos
  have hW : 0 < W := D.jangWeight_pos u p
  have hU := D.tangentNorm_nonneg p U
  have hV := D.tangentNorm_nonneg p V
  have hlu : D.tangentNorm p U ≤ W := weight_ge D u p
  have h0 := (abs_le.mp (hb.dtrace U)).1
  have h1 := (abs_le.mp (hb.dform U)).2
  have h2 := (abs_le.mp (hb.form V U)).2
  have h3 := (abs_le.mp (hb.form U V)).2
  have hx := mul_le_mul (hb.K_offset u) (axial_bound D hu p) (abs_nonneg _) hC.le
  rw [← abs_mul] at hx
  have h4 := (abs_le.mp hx).1
  apply (mul_le_mul_iff_right₀ hW).mp
  have hlt := mul_le_mul_of_nonneg_left h0 (sq_nonneg W)
  have hl1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU hlu 3) hC.le
  have hl2 := mul_le_mul_of_nonneg_left hlu (mul_nonneg hC.le hV)
  have hl3 := mul_le_mul_of_nonneg_left hlu (mul_nonneg hC.le (sq_nonneg W))
  dsimp only [U,V,W] at *
  linarith only [trace_deriv hc D hu, hlt, h1, h2, h3, h4, hl1, hl2, hl3]

theorem Bounds.energy_lower (hc : p ∈ c.chart.source) (hb : Bounds D χ C p)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (hν : 0 ≤ ν) (hm : |m * u p| ≤ C)
    (heq : ∀ᶠ x in 𝓝 p, D.regularizedJang D.secondFundamentalForm m u x +
      ν * D.laplacian u x = 0) :
    m * D.jangWeight u p * D.tangentNorm p (D.gradient u p) ^ 2 -
      10 * C * ((1 + ν * D.jangWeight u p) * D.jangWeight u p ^ 2 +
        D.tangentNorm p (D.gradient (D.gradientEnergy u) p)) ≤
      L D u ν (D.gradientEnergy u) p := by
  refine energy_algebra (D.jangWeight_pos u p) hν hb.pos.le (D.tangentNorm_nonneg _ _) ?_
    (hb.force_bound hm) (axial_bound D hu p) ?_ (hb.trace_lower hc hu) (energy_eq hc hu hν heq)
  · rw [weight_sq]
    linarith only [hb.pos, hb.ric (D.gradient u p)]
  · letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
    have h := MetricContraction.apply_sq_le_normSq_mul_norm_sq (D.hessianTensor u p)
      (D.gradient u p) (D.gradient u p)
    rw [← D.tangentNorm_eq_bundle_norm] at h
    apply h.trans
    rw [mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (D.tangentNorm_nonneg _ _) (weight_ge D u p) _)
      (D.intrinsicTensorNormSq_nonneg _ _)

end JSPPenrose.AMOuter.Gradient
