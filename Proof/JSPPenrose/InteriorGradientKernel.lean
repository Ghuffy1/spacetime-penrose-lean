module

public import JSPPenrose.IntrinsicCoordinateEnergy
public import JSPPenrose.WeakGradientConstancy
public import JSPPenrose.CoordinateWeakSourceH1
public import EllipticPdes.Sobolev.Graph

/-!
The scalar pullbacks in a fixed interior ball have genuine Sobolev graph
classes. Intrinsic gradient energy tending to zero forces their coordinate
gradient classes to tend to zero by the actual metric comparison and
chart measure domination. If the value classes converge in L2, closedness
of W1,2 identifies the limiting weak derivative as zero. The resulting
limit is almost everywhere constant on the ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set TopologicalSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace ENNReal

namespace JSPPenrose.SmoothCoordinateChart

open EllipticPdes
open WeakRegularizedSource

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance interiorGradientKernelMeasurableSpace : MeasurableSpace M := borel M
local instance interiorGradientKernelBorelSpace : BorelSpace M := ⟨rfl⟩

private theorem coordinate_gradient_continuousOn
    (chart : SmoothCoordinateChart M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    ContinuousOn (gradient (function ∘ chart.chart.symm)) chart.chart.target := by
  intro point hpoint
  change ContinuousWithinAt (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm
    (fderiv ℝ (function ∘ chart.chart.symm) other)) chart.chart.target point
  exact ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuousAt.comp
    ((chart.scalar_contDiffAt function hfunction hpoint).continuousAt_fderiv
      (by simp))).continuousWithinAt

theorem exists_constant_limit_of_intrinsic_gradient_energy_tendsto_zero
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (htarget : closedBall center radius ⊆ chart.chart.target)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : ∀ point ∈ closedBall center radius, inverse point = chart.chart.symm point)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (closedBall center radius)) ≤
      measureBound • data.volume)
    (sequence : ℕ → M → ℝ)
    (hsmooth : ∀ index, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (sequence index))
    (hsupport : ∀ index, HasCompactSupport (sequence index))
    (limit : Lp ℝ 2 (volume.restrict (ball center radius)))
    (hvalueLimit : Tendsto (fun index =>
      (memLp_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall center radius)
        ball_subset_closedBall
        (fun point hpoint => (chart.scalar_contDiffAt (sequence index) (hsmooth index)
          (htarget hpoint)).continuousAt.continuousWithinAt) 2).toLp
          (sequence index ∘ chart.chart.symm)) atTop (𝓝 limit))
    (henergy : Tendsto (fun index => ∫ point,
      data.tangentNorm point (data.gradient (sequence index) point) ^ 2 ∂data.volume)
      atTop (𝓝 0)) :
    ∃ constant : ℝ,
      (limit : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball center radius)] (fun _ => constant) := by
  let domain := ball center radius
  have hopen : IsOpen domain := isOpen_ball
  let coordinate (index : ℕ) := sequence index ∘ chart.chart.symm
  have hcoordinate (index : ℕ) : ContinuousOn (coordinate index) (closedBall center radius) :=
    fun point hpoint => (chart.scalar_contDiffAt (sequence index) (hsmooth index)
      (htarget hpoint)).continuousAt.continuousWithinAt
  have hgradient (index : ℕ) : ContinuousOn (gradient (coordinate index))
      (closedBall center radius) :=
    (coordinate_gradient_continuousOn chart (sequence index) (hsmooth index)).mono htarget
  have hvalueMem (index : ℕ) : MemLp (coordinate index) 2 (volume.restrict domain) :=
    memLp_of_continuousOn_compact hopen.measurableSet (isCompact_closedBall center radius)
      ball_subset_closedBall (hcoordinate index) 2
  have hgradientMem (index : ℕ) : MemLp (gradient (coordinate index)) 2 (volume.restrict domain) :=
    memLp_of_continuousOn_compact hopen.measurableSet (isCompact_closedBall center radius)
      ball_subset_closedBall (hgradient index) 2
  let values (index : ℕ) := (hvalueMem index).toLp (coordinate index)
  let gradients (index : ℕ) := (hgradientMem index).toLp (gradient (coordinate index))
  let graph (index : ℕ) : H1Graph volume domain := H1Graph.mk (values index) (gradients index)
  have hvalues : Tendsto values atTop (𝓝 limit) := hvalueLimit
  have hweakGraph (index : ℕ) : graph index ∈ H1Graph.W12 volume domain := by
    apply (H1Graph.mem_W12_iff_hasWeakFDerivOn hopen _).mpr
    have hclassical : ContDiffOn ℝ 1 (coordinate index) domain := by
      intro point hpoint
      exact ((chart.scalar_contDiffAt (sequence index) (hsmooth index)
        (htarget (ball_subset_closedBall hpoint))).of_le
          (by simp : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))).contDiffWithinAt
    have hweak := hasWeakFDerivOn_fderiv (μ := volume) (Ω := ⟨domain, hopen⟩) hclassical
    apply hweak.congr_ae (hvalueMem index).coeFn_toLp.symm
    filter_upwards [(hgradientMem index).coeFn_toLp] with point hpoint
    change fderiv ℝ (coordinate index) point = innerSL ℝ (gradients index point)
    rw [hpoint]
    ext vector
    rw [innerSL_apply_apply, real_inner_comm, EllipticPdes.inner_gradient_right]
  obtain ⟨comparison, hcomparison, hpointwise⟩ :=
    chart.exists_uniform_coordinate_gradient_square_comparison data
      (closedBall center radius) (isCompact_closedBall center radius)
      ⟨center, mem_closedBall_self hradius.le⟩ htarget
  let energy (index : ℕ) := ∫ point,
    data.tangentNorm point (data.gradient (sequence index) point) ^ 2 ∂data.volume
  have hgradientBound (index : ℕ) : ‖gradients index‖ ^ 2 ≤
      (comparison * measureBound.toReal) * energy index := by
    have hnorm : ‖gradients index‖ ^ 2 =
        ∫ point in domain, ‖gradient (coordinate index) point‖ ^ 2 := by
      change ‖(hgradientMem index).toLp (gradient (coordinate index))‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq, H1Graph.inner_toLp_toLp]
      apply integral_congr_ae
      exact Eventually.of_forall fun point => real_inner_self_eq_norm_sq _
    rw [hnorm]
    have hint : IntegrableOn (fun point => ‖gradient (coordinate index) point‖ ^ 2)
        (closedBall center radius) volume :=
      ((hgradient index).norm.pow 2).integrableOn_compact (isCompact_closedBall center radius)
    apply (setIntegral_mono_set hint (Eventually.of_forall fun point => sq_nonneg _)
      (Eventually.of_forall fun point hpoint => ball_subset_closedBall hpoint)).trans
    exact chart.coordinate_gradient_square_integral_le_of_inverse_measure_bound data
      (closedBall center radius) (isCompact_closedBall center radius) htarget inverse hinverse hinverseEq
      measureBound hmeasureBound hdomination comparison hcomparison.le
      (sequence index) (hsmooth index) (hsupport index) (hpointwise _ (hsmooth index))
  have hgradientNormSquared : Tendsto (fun index => ‖gradients index‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun index => sq_nonneg _) hgradientBound (by
      simpa only [mul_zero] using henergy.const_mul (comparison * measureBound.toReal))
  have hgradients : Tendsto gradients atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hroot := (Real.continuous_sqrt.tendsto 0).comp hgradientNormSquared
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hroot
  have hgraphLimit : Tendsto graph atTop (𝓝 (H1Graph.mk limit 0)) :=
    H1Graph.tendsto_iff.mpr ⟨hvalues, hgradients⟩
  have hlimitGraph : H1Graph.mk limit 0 ∈ H1Graph.W12 volume domain :=
    H1Graph.isClosed_W12.mem_of_tendsto hgraphLimit (Eventually.of_forall hweakGraph)
  have hzeroWeak : HasWeakFDerivOn ⟨domain, hopen⟩ (limit : SpatialPoint → ℝ)
      (0 : SpatialPoint → SpatialPoint →L[ℝ] ℝ) volume := by
    have h := (H1Graph.mem_W12_iff_hasWeakFDerivOn hopen (H1Graph.mk limit 0)).mp hlimitGraph
    apply h.congr_ae EventuallyEq.rfl
    filter_upwards [Lp.coeFn_zero SpatialPoint 2 (volume.restrict domain)] with point hpoint
    change innerSL ℝ ((0 : Lp SpatialPoint 2 (volume.restrict domain)) point) = 0
    rw [hpoint, Pi.zero_apply, map_zero]
  exact WeakGradientConstancy.ae_constant_of_zero_weak_derivative
    domain hopen (convex_ball center radius).isPreconnected (limit : SpatialPoint → ℝ) hzeroWeak

end JSPPenrose.SmoothCoordinateChart

end
