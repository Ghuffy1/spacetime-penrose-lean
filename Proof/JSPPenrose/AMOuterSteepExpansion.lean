import JSPPenrose.AMOuterSteepLevels
import JSPPenrose.LevelTensorTrace
import JSPPenrose.LevelMeanCurvatureVariation

/-! The level expansion differs from capillary height by order one over the slope on steep strips. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Chart
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M} {x : SpatialPoint}

open SmoothInitialData
variable {C : ℝ}

private theorem defect_identity {W g d h T k z : ℝ} (hw : 0 < W) (hg : 0 < g)
    (hs : W ^ 2 = 1 + g ^ 2)
    (he : (1 + ν * W) * d - h / W ^ 2 = W * (T - k / W ^ 2 + z)) :
    g * ((d - h / g ^ 2) / g - (T - k / g ^ 2) - z) =
      (W - g) * (T - k / g ^ 2 + z) + k / (g ^ 2 * W) - ν * W * d - h / (g ^ 2 * W ^ 2) := by
  field_simp at he ⊢
  linear_combination g ^ 2 * he + (W * k - h) * hs

private theorem defect_le {W g d h T k z : ℝ} (hw : 2 ≤ W) (hg : 0 ≤ g)
    (hs : W ^ 2 = 1 + g ^ 2) (hn : 0 ≤ ν) (hν : ν * W ^ 3 ≤ 1)
    (hc : 0 ≤ C) (hd : |d| ≤ C * W ^ 2) (hh : |h| ≤ C * W ^ 4)
    (ht : |T| ≤ C) (hk : |k| ≤ C * g ^ 2) (hz : |z| ≤ C)
    (he : (1 + ν * W) * d - h / W ^ 2 = W * (T - k / W ^ 2 + z)) :
    W * |(d - h / g ^ 2) / g - (T - k / g ^ 2) - z| ≤ 18 * C := by
  have hw' : 0 < W := by linarith only [hw]
  have hg' : 0 < g := by nlinarith only [hw,hg,hs]
  have hsg : W ≤ 2 * g := by nlinarith only [hw,hg,hs]
  have hsq : W ^ 2 ≤ 4 * g ^ 2 := by nlinarith only [hw,hs]
  have hg0 : 0 ≤ W - g := by nlinarith only [hw,hg,hs]
  have hg1 : W - g ≤ 1 := by nlinarith only [hw,hg,hs]
  have h1 : |(W - g) * (T - k / g ^ 2 + z)| ≤ 3 * C := by
    rw [abs_mul,abs_of_nonneg hg0]
    apply (mul_le_of_le_one_left (abs_nonneg _) hg1).trans
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_sub _ _) hz).trans
    rw [abs_div, abs_of_pos (sq_pos_of_pos hg')]
    linarith only [ht,(div_le_iff₀ (sq_pos_of_pos hg')).mpr hk]
  have h2 : |k / (g ^ 2 * W)| ≤ C := by
    rw [abs_div, abs_of_pos (by positivity : 0 < g ^ 2 * W),div_le_iff₀ (by positivity)]
    linarith only [hk,mul_le_mul_of_nonneg_left (show 1 ≤ W by linarith only [hw])
      (show 0 ≤ C * g ^ 2 by positivity)]
  have h3 : |ν * W * d| ≤ C := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ ν * W by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg hn hw'.le),
      mul_le_mul_of_nonneg_left hν hc]
  have h4 : |h / (g ^ 2 * W ^ 2)| ≤ 4 * C := by
    rw [abs_div, abs_of_pos (by positivity : 0 < g ^ 2 * W ^ 2),div_le_iff₀ (by positivity)]
    linarith only [hh,mul_le_mul_of_nonneg_left hsq (show 0 ≤ C * W ^ 2 by positivity)]
  apply (mul_le_mul_of_nonneg_right hsg (abs_nonneg _)).trans
  rw [mul_assoc, ← abs_of_pos hg', ← abs_mul, abs_of_pos hg',
    defect_identity hw' hg' hs he]
  have hj := (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)
  linarith only [hj]

theorem regular_of_weight (hw : 2 ≤ D.jangWeight u p) :
    mvfderiv (I:=𝓡∂ 3) u p ≠ 0 := by
  intro hz
  have he := Gradient.weight_sq D u p
  rw [(D.gradient_eq_zero_iff u p).mpr hz,
    (D.tangentNorm_eq_zero_iff p _).mpr rfl] at he
  nlinarith only [hw,he]

theorem steep_expansion {χ : M → ℝ} (hc : Gradient.Bounds D χ C p)
    (hd : DerivBound D u p C) (hw : 2 ≤ D.jangWeight u p) (hn : 0 ≤ ν)
    (hν : ν * D.jangWeight u p ^ 3 ≤ 1) (hz : |m * u p| ≤ C)
    (he : D.regularizedJang D.secondFundamentalForm m u p + ν * D.laplacian u p = 0) :
    D.jangWeight u p * |D.levelMeanCurvature u p - D.levelTensorTrace u p - m * u p| ≤
      18 * C := by
  have hk := hc.form (D.gradient u p) (D.gradient u p)
  rw [mul_assoc,← sq] at hk
  have h := defect_le hw (D.tangentNorm_nonneg _ _) (Gradient.weight_sq D u p) hn hν hc.pos.le
    hd.lap hd.axial hc.trace hk hz (Gradient.eqn he)
  have hpair (A : IntrinsicTensorField M) :
      A p (D.unitGradient u p) (D.unitGradient u p) =
        A p (D.gradient u p) (D.gradient u p) / D.tangentNorm p (D.gradient u p) ^ 2 := by
    simp only [unitGradient,map_smul,_root_.smul_apply,smul_eq_mul,div_eq_mul_inv,inv_pow]
    ring
  rw [levelMeanCurvature,levelTensorTrace,hpair,hpair D.secondFundamentalForm]
  exact h

end JSPPenrose.AMOuter.Chart
