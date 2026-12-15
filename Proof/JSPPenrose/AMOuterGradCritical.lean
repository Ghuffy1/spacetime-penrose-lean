import JSPPenrose.AMOuterGradProduct
import JSPPenrose.AMOuterGradLower

/-! Exact cancellation at a weighted energy maximum. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Gradient
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u f g χ : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M}
open SmoothInitialData

variable {B C : ℝ}

theorem second_balance (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u)
    (hχ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ) (hp : (𝓡∂ 3).IsInteriorPoint p)
    (hm : IsLocalMax (score D u χ B) p) (hx : 0 ≤ χ p) (hν : 0 ≤ ν)
    (heq : D.regularizedJang D.secondFundamentalForm m u p + ν * D.laplacian u p = 0) :
    χ p ^ 5 * L D u ν (D.gradientEnergy u) p +
      D.gradientEnergy u p * (4 * χ p ^ 4 * L D u ν χ p -
        20 * χ p ^ 3 * Q D u ν (D.gradient χ p) (D.gradient χ p)) +
      2 * B * χ p * (u p * D.jangWeight u p * forcing D u m p +
        (1 / D.jangWeight u p ^ 2 + ν * D.jangWeight u p) * D.tangentNorm p (D.gradient u p) ^ 2) -
      16 * B * u p * (1 / D.jangWeight u p ^ 2 + ν * D.jangWeight u p) *
        D.metric.inner p (D.gradient χ p) (D.gradient u p) ≤ 0 := by
  have h := L_max D u hν (score_smooth D B hu hχ) hp hm
  have he' := D.gradientEnergy_smooth u hu
  have h1 : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun x => χ x ^ 4) := hχ.pow 4
  have h2 : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun x => u x ^ 2) := hu.pow 2
  have h3 : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun x => B * u x ^ 2) :=
    contMDiff_const.mul h2
  unfold score at h
  have h4 : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun x => χ x ^ 4 * D.gradientEnergy u x) := h1.mul he'
  rw [L_add D u ν h4 h3, L_mul D u ν h1 he', L_scale D u ν B h2,
    L_sq D u ν hu, L_fourth D u ν hχ, eqn heq, grad_fourth D hχ,
    Q_scale D u ν _ (D.gradient χ p), Q_axis D u ν (D.gradient u p), ← D.tangentNorm_sq] at h
  have hg := congrArg (Q D u ν (D.gradient χ p)) (grad_balance hu hχ hp hm)
  rw [Q_add, Q_add, Q_scale', Q_scale', Q_scale', Q_zero, Q_axis] at hg
  have h1 := mul_nonpos_of_nonneg_of_nonpos hx h
  linear_combination h1 - 8 * hg

theorem energy_value (D : SmoothInitialData M) (u : M → ℝ) (p : M) :
    D.gradientEnergy u p = D.tangentNorm p (D.gradient u p) ^ 2 / 2 := by
  unfold gradientEnergy
  rw [D.tangentNorm_sq]
  ring

theorem Bounds.velocity (hb : Bounds D χ C p) (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u)
    (hχ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ) (hp : (𝓡∂ 3).IsInteriorPoint p)
    (hm : IsLocalMax (score D u χ B) p) (hx : 0 ≤ χ p) (hB : 0 ≤ B) :
    χ p ^ 4 * D.tangentNorm p (D.gradient (D.gradientEnergy u) p) ≤
      2 * χ p ^ 3 * D.jangWeight u p ^ 2 * C + 2 * B * |u p| * D.jangWeight u p := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  have hg := grad_balance hu hχ hp hm
  rw [add_assoc, add_eq_zero_iff_eq_neg] at hg
  have h := congrArg norm hg
  simp only [norm_neg] at h
  have h' := h.le.trans (norm_add_le _ _)
  have he : 0 ≤ D.gradientEnergy u p := by rw [energy_value]; positivity
  rw [norm_smul, norm_smul, norm_smul] at h'
  simp only [← D.tangentNorm_eq_bundle_norm, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ χ p ^ 4 by positivity),
    abs_of_nonneg (show 0 ≤ 4 * χ p ^ 3 * D.gradientEnergy u p by positivity),
    abs_mul (2 * B) (u p), abs_of_nonneg (show 0 ≤ 2 * B by positivity)] at h'
  apply h'.trans
  apply add_le_add _ (mul_le_mul_of_nonneg_left (weight_ge D u p) (by positivity))
  apply (mul_le_mul_of_nonneg_left hb.grad (by positivity)).trans
  apply mul_le_mul_of_nonneg_right _ hb.pos.le
  rw [energy_value, weight_sq]
  linarith only [pow_nonneg hx 3]

theorem Bounds.cutoff (hb : Bounds D χ C p) (u : M → ℝ) (hν : 0 ≤ ν) :
    -(2 * C * (1 + ν * D.jangWeight u p)) ≤ L D u ν χ p ∧
    Q D u ν (D.gradient χ p) (D.gradient χ p) ≤ C ^ 2 * (1 + ν * D.jangWeight u p) ∧
    |D.metric.inner p (D.gradient χ p) (D.gradient u p)| ≤ C * D.jangWeight u p := by
  have hc := hb.pos
  have hw := D.jangWeight_pos u p
  have ha : 0 < 1 + ν * D.jangWeight u p := by positivity
  refine ⟨?_, ?_, (inner_bound D _ _).trans
    (mul_le_mul hb.grad (weight_ge D u p) (D.tangentNorm_nonneg _ _) hc.le)⟩
  · have h : D.hessianTensor χ p (D.gradient u p) (D.gradient u p) / D.jangWeight u p ^ 2 ≤ C := by
      rw [div_le_iff₀ (by positivity), weight_sq]
      linarith only [hc, (abs_le.mp (hb.hess (D.gradient u p))).2]
    unfold L
    linarith only [h, mul_le_mul_of_nonneg_left (abs_le.mp hb.lap).1 ha.le,
      show 0 ≤ C * ν * D.jangWeight u p by positivity]
  · unfold Q
    rw [← D.tangentNorm_sq, ← sq]
    apply (sub_le_self _ (by positivity)).trans
    rw [mul_comm (C ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (D.tangentNorm_nonneg _ _) hb.grad 2) ha.le

end JSPPenrose.AMOuter.Gradient
