import JSPPenrose.AMOuterHeightTrace

/-! The drift of the energy is canceled by differentiating the height cutoff. -/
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

private theorem parallel_algebra {W P V h A d y ν F R q : ℝ}
    (hW : 1 ≤ W) (hν : 0 ≤ ν) (hs : ν * W ^ 3 ≤ 1) (hC : 0 ≤ C)
    (hR : -C * W ^ 2 ≤ R) (hF : |F| ≤ 3 * C)
    (ha : |h| ≤ W * V) (hA : h ^ 2 ≤ A * W ^ 4)
    (hb : h = β * (W^2 - 1))
    (hd : -(2 * C * W ^ 2 + 2 * C * |β|) ≤ W * d)
    (he : y = (1 + ν * W) * (A + R) + W * (d + P * q) +
        F * h / ((1 + ν * W) * W) + V ^ 2 / W ^ 2 -
        (2 + ν * W / (1 + ν * W)) * h ^ 2 / W ^ 4) :
    P * W * q - 4 * C * W ^ 2 - 8 * C * |β| ≤ y - β * W * F := by
  have hw := one_pos.trans_le hW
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
  have h4 : -(6 * C * |β|) ≤ F * h / ((1 + ν * W) * W) - β * W * F := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    have hj : |F * β| ≤ 3 * C * |β| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hF (abs_nonneg β)
    have hh := mul_le_mul_of_nonneg_right (abs_le.mp hj).2
      (by positivity : 0 ≤ 1 + ν * W ^ 3)
    rw [hb]
    linarith only [hh, mul_le_mul_of_nonneg_left hs
      (by positivity : 0 ≤ C * |β|), mul_le_mul_of_nonneg_left hW
      (by positivity : 0 ≤ C * |β|), show 0 ≤ C * |β| * ν * W^2 by positivity]
  have hv : ν * W ≤ 1 := (mul_le_mul_of_nonneg_left (le_self_pow₀ hW (by decide : 3 ≠ 0)) hν).trans hs
  rw [he, mul_div_assoc (2 + ν * W / (1 + ν * W))]
  linarith only [mul_le_mul_of_nonneg_left h1 hp.le, h2,
    mul_le_mul_of_nonneg_right h3 (show 0 ≤ h ^ 2 / W ^ 4 by positivity), h4, hd,
    mul_le_mul_of_nonneg_left hR hp.le,
    mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ C * W^2)]

theorem Bounds.parallel_energy (hc : p ∈ c.chart.source) (hb : Bounds D χ C p)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (hν : 0 ≤ ν)
    (hs : ν * D.jangWeight u p ^ 3 ≤ 1) (hm : |m * u p| ≤ C)
    (hβ : D.gradient (D.gradientEnergy u) p = β • D.gradient u p)
    (heq : ∀ᶠ x in 𝓝 p, D.regularizedJang D.secondFundamentalForm m u x +
      ν * D.laplacian u x = 0) :
    m * D.jangWeight u p * D.tangentNorm p (D.gradient u p) ^ 2 -
      4 * C * D.jangWeight u p ^ 2 - 8 * C * |β| ≤
      L D u ν (D.gradientEnergy u) p - β * D.jangWeight u p * forcing D u m p := by
  refine parallel_algebra (weight_one D u p) hν hs hb.pos.le ?_
    (hb.force_bound hm) (axial_bound D hu p) ?_ (axial_parallel hu hβ)
    (hb.parallel_lower hc hu hβ) (energy_eq hc hu hν heq)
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
