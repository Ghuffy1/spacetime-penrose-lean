module

public import JSPPenrose.InteriorMetricWeakModel

/-!
Regional C1 convergence and the actual normalized scalar equation give
the homogeneous local weak model at an interior point. The compact
coordinate set supplies the neighborhood needed to convert within
derivatives to ordinary derivatives on the smaller open ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold
open EllipticPdes.Sobolev EllipticPdes.Regularity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem interior_weak_model_of_actual_C1_limit
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (sequence : ℕ → M → ℝ) (limit drift regularizer forcing : M → ℝ)
    (center : M) (hcenter : center ∈ chart.chart.source)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (houter : radius < outerRadius)
    (htarget : closedBall (chart.chart center) outerRadius ⊆ chart.chart.target)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (scales : ℕ → ℝ) (hscales : Tendsto scales atTop (𝓝 0))
    (hsequence : ∀ᶠ index in atTop, ∀ point ∈ closedBall (chart.chart center) outerRadius,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) (chart.chart.symm point))
    (hlimit : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 limit)
    (hderivatives : TendstoUniformlyOn
      (fun index => fderivWithin ℝ (sequence index ∘ chart.chart.symm)
        (closedBall (chart.chart center) outerRadius))
      (fderivWithin ℝ (limit ∘ chart.chart.symm)
        (closedBall (chart.chart center) outerRadius))
      atTop (closedBall (chart.chart center) outerRadius))
    (hequation : ∀ᶠ index in atTop, ∀ point ∈ ball (chart.chart center) radius,
      -data.laplacian (sequence index) (chart.chart.symm point) =
        data.regularizedLaplacianSource (sequence index) drift
          (fun other => scales index * regularizer other)
          (fun other => scales index * forcing other) (chart.chart.symm point)) :
    ∃ model : WeakComparison.LocalWeakCoordinateModel limit center, model.source = 0 := by
  let base := chart.chart center
  let compact := closedBall base outerRadius
  let region := ball base radius
  have hcompact : IsCompact compact := isCompact_closedBall base outerRadius
  have hcompactNonempty : compact.Nonempty :=
    ⟨base, mem_closedBall_self (hradius.le.trans houter.le)⟩
  have hsubset : region ⊆ compact :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall houter.le)
  have hsequenceCoordinate : ∀ᶠ index in atTop,
      ContDiffOn ℝ 1 (sequence index ∘ chart.chart.symm) region := by
    filter_upwards [hsequence] with index hindex
    intro point hpoint
    exact ((chart.scalar_contDiffAt_of_contMDiffAt_two (sequence index)
      (htarget (hsubset hpoint)) (hindex point (hsubset hpoint))).of_le
        (by norm_num)).contDiffWithinAt
  have hweakSequence : ∀ᶠ index in atTop,
      LocalWeakSol region (weightedInverseMetric (chart.metricInCoordinates data))
        (fun _ _ => 0) (fun _ => 0)
        (chart.scaledCoordinateSource data (sequence index) drift regularizer forcing (scales index))
        (sequence index ∘ chart.chart.symm)
        (fun direction => partialD direction (sequence index ∘ chart.chart.symm)) := by
    filter_upwards [hsequence, hequation] with index hindex hequationIndex
    exact chart.normalized_scalar_localWeakSol_on_compact_chart data compact region hcompact
      hcompactNonempty isOpen_ball hsubset htarget (sequence index) drift regularizer forcing
      (scales index) hdrift hregularizer hforcing
      (fun point hpoint => hindex point (hsubset hpoint)) hequationIndex
  have hlimitWeak := chart.regularized_localWeakSol_of_C1_limit data region compact isOpen_ball
    hcompact hsubset htarget sequence limit drift regularizer forcing hdrift hregularizer
    hforcing scales 0 hscales hsequenceCoordinate hsequence hlimit hderivatives
    (fun point hpoint => closedBall_mem_nhds_of_mem (ball_subset_ball houter.le hpoint)) hweakSequence
  exact chart.exists_interior_metric_weak_model data limit drift regularizer forcing center
    hcenter hradius houter htarget hlimit hdrift hlimitWeak

end

end JSPPenrose.SmoothCoordinateChart
