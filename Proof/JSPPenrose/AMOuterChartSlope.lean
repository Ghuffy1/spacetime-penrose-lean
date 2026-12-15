import JSPPenrose.AMOuterChartBackground
import JSPPenrose.AMOuterGradTrace

/-! Quadratic comparison of coordinate and intrinsic slopes near a normalized point. -/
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
open Curvature

theorem diagonal (hx : x ∈ c.chart.target) (hm : c.metricInCoordinates D x = 1) :
    ∀ᶠ y in 𝓝 x, ∀ i : SpatialIndex, c.metricInCoordinates D y i i ≤ 2 := by
  apply eventually_all.mpr
  intro i
  have h := (c.metricEntry_contDiffAt D i i hx).continuousAt
  have hl : c.metricInCoordinates D x i i < 2 := by simp [hm]
  filter_upwards [h.eventually (gt_mem_nhds hl)] with y hy using le_of_lt hy

theorem coordinate_slope (hx : x ∈ c.chart.target)
    (hd : ∀ i : SpatialIndex, c.metricInCoordinates D x i i ≤ 2)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (hm : 0 ≤ m) :
    m / cosine (grad (u ∘ c.chart.symm) x) ≤ 3 * (m * D.jangWeight u (c.chart.symm x)) := by
  let p := c.chart.symm x
  let U := D.gradient u p
  let g := grad (u ∘ c.chart.symm) x
  have h1 (i : SpatialIndex) : g i * g i ≤ D.tangentNorm p U ^ 2 * 2 := by
    have hi : D.tangentNorm p (c.coordinateVector i p) ^ 2 ≤ 2 := by
      dsimp only [p]
      rw [D.tangentNorm_sq, c.coordinateVector_in_chart i hx]
      exact hd i
    have hg : D.metric.inner p U (c.coordinateVector i p) = g i := by
      dsimp only [p,U]
      rw [D.gradient_pairing, c.coordinateVector_derivative i hx (hu.mdifferentiableAt (by simp))]
      rfl
    have h := pow_le_pow_left₀ (abs_nonneg _) (Gradient.inner_bound D U (c.coordinateVector i p)) 2
    rw [sq_abs, hg, mul_pow] at h
    rw [← sq]
    exact h.trans (mul_le_mul_of_nonneg_left hi (sq_nonneg _))
  have h2 : d₁ g g ≤ 3 * (D.tangentNorm p U ^ 2 * 2) := by
    have ha := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h1 i)
    simpa only [d₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] using ha
  have hw := D.jangWeight_pos u p
  have h3 : Real.sqrt (1 + d₁ g g) ≤ 3 * D.jangWeight u p := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (add_nonneg zero_le_one (d₁_nonneg g)), mul_pow, Gradient.weight_sq]
    dsimp only [U] at h2
    linarith only [h2, sq_nonneg (D.tangentNorm p (D.gradient u p))]
  rw [cosine, div_inv_eq_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h3 hm

end JSPPenrose.AMOuter.Chart
