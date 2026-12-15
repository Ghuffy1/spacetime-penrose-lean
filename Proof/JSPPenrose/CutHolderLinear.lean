import JSPPenrose.FrozenHolderRealization

/-! Stability of the chart condition under real linear combinations.
The two exponents in a sum need not agree. -/
noncomputable section
namespace JSPPenrose.ChartComparison
open Set Metric Filter Manifold
open scoped Topology NNReal ENNReal ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

omit [T2Space M] in
private theorem diff_in_chart {D : Set M} {f : M → ℝ}
    (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 f D) (e : SmoothCoordinateChart M)
    {y : SpatialPoint} (hy : y ∈ e.chart.target) (inside : e.chart.symm y ∈ interior D) :
    DifferentiableAt ℝ (f ∘ e.chart.symm) y := by
  have reg := (hf _ (interior_subset inside)).contMDiffAt (mem_interior_iff_mem_nhds.mp inside)
  exact (e.scalar_contDiffAt_of_contMDiffAt_one f hy reg).differentiableAt one_ne_zero

theorem CutChartGradientHolder.add {D : Set M} {f g : M → ℝ}
    (a : CutChartGradientHolder D f) (b : CutChartGradientHolder D g)
    (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 f D) (hg : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 g D) :
    CutChartGradientHolder D (f + g) := by
  intro e x r hr sub
  obtain ⟨C,α,hα,F⟩ := a e x r hr sub
  obtain ⟨J,β,hβ,G⟩ := b e x r hr sub
  let S := ball x r ∩ e.chart.symm ⁻¹' interior D
  let d : ℝ≥0 := ⟨r+r,by positivity⟩
  have diam : ∀ y ∈ S, ∀ z ∈ S, edist y z ≤ (d : ℝ≥0∞) := by
    intro y hy z hz
    have h : dist y z ≤ (d:ℝ) :=
      (dist_triangle_right y z x).trans (add_le_add (mem_ball.mp hy.1).le (mem_ball.mp hz.1).le)
    rw [edist_dist]
    exact (ENNReal.ofReal_le_ofReal h).trans_eq ENNReal.ofReal_coe_nnreal
  let γ := min α β
  have a' := F.of_le diam (show γ ≤ α from min_le_left _ _)
  have b' := G.of_le diam (show γ ≤ β from min_le_right _ _)
  have eq (y : SpatialPoint) (hy : y ∈ S) :
      gradient ((f+g) ∘ e.chart.symm) y =
        gradient (f ∘ e.chart.symm) y + gradient (g ∘ e.chart.symm) y := by
    have ty := sub (ball_subset_closedBall hy.1)
    change gradient ((f ∘ e.chart.symm) + (g ∘ e.chart.symm)) y = _
    unfold gradient
    rw [fderiv_add (diff_in_chart hf e ty hy.2) (diff_in_chart hg e ty hy.2),map_add]
  let K := C * d ^ ((α:ℝ) - γ) + J * d ^ ((β:ℝ) - γ)
  refine ⟨(K : ℝ).toNNReal,γ,lt_min hα hβ,?_⟩
  apply CompactFlatHessian.holderOnWith_of_real_distance_bound K K.coe_nonneg γ
  intro y hy z hz
  rw [eq y hy,eq z hz]
  refine (dist_add_add_le _ _ _ _).trans ((add_le_add (a'.dist_le hy hz) (b'.dist_le hy hz)).trans ?_)
  unfold K
  rw [NNReal.coe_add,add_mul]

theorem CutChartGradientHolder.smul {D : Set M} {f : M → ℝ}
    (a : CutChartGradientHolder D f) (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 f D) (c : ℝ) :
    CutChartGradientHolder D (c • f) := by
  intro e x r hr sub
  obtain ⟨C,α,hα,F⟩ := a e x r hr sub
  let S := ball x r ∩ e.chart.symm ⁻¹' interior D
  have eq (y : SpatialPoint) (hy : y ∈ S) :
      gradient ((c • f) ∘ e.chart.symm) y = c • gradient (f ∘ e.chart.symm) y := by
    have ty := sub (ball_subset_closedBall hy.1)
    change gradient (c • (f ∘ e.chart.symm)) y = _
    unfold gradient
    rw [fderiv_const_smul (diff_in_chart hf e ty hy.2),map_smul]
  refine ⟨(‖c‖ * C).toNNReal,α,hα,?_⟩
  apply CompactFlatHessian.holderOnWith_of_real_distance_bound (‖c‖ * C) (by positivity) α
  intro y hy z hz
  rw [eq y hy,eq z hz,dist_smul₀,mul_assoc]
  exact mul_le_mul_of_nonneg_left (F.dist_le hy hz) (norm_nonneg _)

end JSPPenrose.ChartComparison
