module

public import JSPPenrose.ManifoldDirichletKernel
public import JSPPenrose.InteriorGradientKernel
public import JSPPenrose.ChartLpTransfer

/-!
Global L2 convergence transports through actual inverse charts. The
metric gradient-energy comparison then proves that the local limit is
almost everywhere constant. All required chart balls, inverse maps, and
measure bounds are chosen from the existing smooth geometry.

For actual smooth generators with support in a fixed truncation, zero
limiting intrinsic gradient energy consequently forces the global L2
limit to be zero. Local zero weak derivatives and local constants are
conclusions of the preceding analytic passage.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set TopologicalSpace
open scoped Topology Manifold ContDiff ENNReal

namespace JSPPenrose

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance globalGradientKernelMeasurableSpace : MeasurableSpace M := borel M
local instance globalGradientKernelBorelSpace : BorelSpace M := ⟨rfl⟩

namespace SmoothCoordinateChart

theorem ae_constant_pullback_of_global_L2_and_gradient_energy_limit
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (htarget : closedBall center radius ⊆ chart.chart.target)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : ∀ point ∈ closedBall center radius, inverse point = chart.chart.symm point)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (closedBall center radius)) ≤
      bound • data.volume)
    (sequence : ℕ → M → ℝ)
    (hsmooth : ∀ index, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (sequence index))
    (hsupport : ∀ index, HasCompactSupport (sequence index))
    (classes : ℕ → Lp ℝ 2 data.volume) (limit : Lp ℝ 2 data.volume)
    (hclasses : ∀ index, (classes index : M → ℝ) =ᵐ[data.volume] sequence index)
    (hvalueLimit : Tendsto classes atTop (𝓝 limit))
    (henergy : Tendsto (fun index => ∫ point,
      data.tangentNorm point (data.gradient (sequence index) point) ^ 2 ∂data.volume)
      atTop (𝓝 0)) :
    ∃ constant : ℝ, (fun point => limit (chart.chart.symm point))
      =ᵐ[volume.restrict (ball center radius)] (fun _ => constant) := by
  have hballDomination : Measure.map inverse (volume.restrict (ball center radius)) ≤
      bound • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume ball_subset_closedBall) hinverse).trans
      hdomination
  let pullback : Lp ℝ 2 data.volume →L[ℝ] Lp ℝ 2 (volume.restrict (ball center radius)) :=
    ChartLpTransfer.pullback inverse hinverse bound hbound hballDomination
  have hpullback (value : Lp ℝ 2 data.volume) :
      (pullback value : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball center radius)]
        (fun point => value (chart.chart.symm point)) := by
    filter_upwards [ChartLpTransfer.pullback_ae_eq inverse hinverse bound hbound hballDomination value,
      ae_restrict_mem isOpen_ball.measurableSet] with point hpoint hmember
    exact hpoint.trans (congrArg value (hinverseEq point (ball_subset_closedBall hmember)))
  have hclassPullback (index : ℕ) :
      (fun point => classes index (chart.chart.symm point))
        =ᵐ[volume.restrict (ball center radius)]
          (sequence index ∘ chart.chart.symm) := by
    have hcomp := ae_eq_comp' hinverse.aemeasurable (hclasses index)
      (Measure.absolutelyContinuous_of_le_smul hballDomination)
    filter_upwards [hcomp, ae_restrict_mem isOpen_ball.measurableSet] with point hpoint hmember
    simpa only [Function.comp_apply, hinverseEq point (ball_subset_closedBall hmember)] using hpoint
  have hlocalClasses (index : ℕ) : pullback (classes index) =
      (WeakRegularizedSource.memLp_of_continuousOn_compact isOpen_ball.measurableSet
        (isCompact_closedBall center radius) ball_subset_closedBall
        (fun point hpoint => (chart.scalar_contDiffAt (sequence index) (hsmooth index)
          (htarget hpoint)).continuousAt.continuousWithinAt) 2).toLp
            (sequence index ∘ chart.chart.symm) := by
    apply Lp.ext
    exact ((hpullback (classes index)).trans (hclassPullback index)).trans
      (MemLp.coeFn_toLp _).symm
  have hlocalLimit : Tendsto (fun index =>
      (WeakRegularizedSource.memLp_of_continuousOn_compact isOpen_ball.measurableSet
        (isCompact_closedBall center radius) ball_subset_closedBall
        (fun point hpoint => (chart.scalar_contDiffAt (sequence index) (hsmooth index)
          (htarget hpoint)).continuousAt.continuousWithinAt) 2).toLp
            (sequence index ∘ chart.chart.symm)) atTop (𝓝 (pullback limit)) := by
    apply ((pullback.continuous.tendsto limit).comp hvalueLimit).congr
    exact hlocalClasses
  obtain ⟨constant, hconstant⟩ :=
    chart.exists_constant_limit_of_intrinsic_gradient_energy_tendsto_zero data center hradius
      htarget inverse hinverse hinverseEq bound hbound hdomination sequence hsmooth hsupport
      (pullback limit) hlocalLimit henergy
  exact ⟨constant, (hpullback limit).symm.trans hconstant⟩

end SmoothCoordinateChart

namespace ManifoldMixedGraph

theorem local_coordinate_constant_of_global_L2_and_gradient_energy_limit
    (data : SmoothInitialData M) (center : M) (hcenter : (𝓡∂ 3).IsInteriorPoint center)
    (sequence : ℕ → M → ℝ)
    (hsmooth : ∀ index, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (sequence index))
    (hsupport : ∀ index, HasCompactSupport (sequence index))
    (classes : ℕ → Lp ℝ 2 data.volume) (limit : Lp ℝ 2 data.volume)
    (hclasses : ∀ index, (classes index : M → ℝ) =ᵐ[data.volume] sequence index)
    (hvalueLimit : Tendsto classes atTop (𝓝 limit))
    (henergy : Tendsto (fun index => ∫ point,
      data.tangentNorm point (data.gradient (sequence index) point) ^ 2 ∂data.volume)
      atTop (𝓝 0)) :
    ∃ radius : ℝ, 0 < radius ∧ ∃ constant : ℝ,
      (fun point => limit ((interiorSmoothCoordinateChart center).chart.symm point))
        =ᵐ[volume.restrict
          (ball ((interiorSmoothCoordinateChart center).chart center) radius)]
            (fun _ => constant) := by
  let chart := interiorSmoothCoordinateChart center
  let coordinateCenter := chart.chart center
  obtain ⟨region, hregion, hcenterRegion, _hregionSource, forward, backward,
    hforward, _hbackward, coordinate, inverse, _hcoordinate, hinverse,
    _hcoordinateEq, hinverseEq, _hcoordinateDomination, hinverseDomination⟩ :=
    data.exists_local_chart_measure_dominations center
  let target := chart.chart.target ∩ chart.chart.symm ⁻¹' region
  have htargetOpen : IsOpen target := chart.chart.isOpen_inter_preimage_symm hregion
  have hcenterTarget : coordinateCenter ∈ target := by
    have hsource := mem_interiorSmoothCoordinateChart_source hcenter
    refine ⟨chart.chart.map_source hsource, ?_⟩
    change chart.chart.symm (chart.chart center) ∈ region
    rw [chart.chart.left_inv hsource]
    exact hcenterRegion
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp (htargetOpen.mem_nhds hcenterTarget)
  have hhalf : 0 < radius / 2 := half_pos hradius
  have hclosed : closedBall coordinateCenter (radius / 2) ⊆ target :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hclosedTarget : closedBall coordinateCenter (radius / 2) ⊆ chart.chart.target :=
    fun point hp => (hclosed hp).1
  have hclosedImage : closedBall coordinateCenter (radius / 2) ⊆
      (extChartAt (𝓡∂ 3) center) '' region := by
    intro point hp
    have hmem := hclosed hp
    refine ⟨chart.chart.symm point, hmem.2, ?_⟩
    change chart.chart (chart.chart.symm point) = point
    exact chart.chart.right_inv hmem.1
  have hinverseBall : ∀ point ∈ closedBall coordinateCenter (radius / 2),
      inverse point = chart.chart.symm point := by
    intro point hp
    simpa only [chart, interiorSmoothCoordinateChart, interiorEuclideanChart_symm_coe] using
      hinverseEq point (hclosedImage hp)
  have hdomination : Measure.map inverse
      (volume.restrict (closedBall coordinateCenter (radius / 2))) ≤ forward • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume hclosedImage) hinverse).trans
      (hinverseDomination.trans (by gcongr; exact Measure.restrict_le_self))
  obtain ⟨constant, hconstant⟩ := chart.ae_constant_pullback_of_global_L2_and_gradient_energy_limit
    data coordinateCenter hhalf hclosedTarget inverse hinverse hinverseBall forward hforward
    hdomination sequence hsmooth hsupport classes limit hclasses hvalueLimit henergy
  exact ⟨radius / 2, hhalf, constant, hconstant⟩

theorem zero_L2_limit_of_vanishing_intrinsic_gradient_energy [ConnectedSpace M]
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (radius : ℝ) (hradius : endChart.radius ≤ radius)
    (hcompact : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)))
    (sequence : ℕ → smoothGenerators (interior (endChart.outerTail radius)ᶜ))
    (classes : ℕ → Lp ℝ 2 data.volume) (limit : Lp ℝ 2 data.volume)
    (hclasses : ∀ index, (classes index : M → ℝ) =ᵐ[data.volume] (sequence index : M → ℝ))
    (hvalueLimit : Tendsto classes atTop (𝓝 limit))
    (henergy : Tendsto (fun index => ∫ point,
      data.tangentNorm point (data.gradient (sequence index) point) ^ 2 ∂data.volume)
      atTop (𝓝 0)) : limit = 0 := by
  apply zero_limit_of_coordinate_local_constants data endChart radius hradius sequence classes limit
    hclasses hvalueLimit
  intro center hcenter
  exact local_coordinate_constant_of_global_L2_and_gradient_energy_limit data center hcenter
    (fun index => (sequence index : M → ℝ)) (fun index => (sequence index).property.1)
    (fun index => generator_compact_support hcompact (sequence index))
    classes limit hclasses hvalueLimit henergy

theorem zero_L2_limit_on_actual_truncation [ConnectedSpace M]
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (radius : ℝ) (hradius : endChart.radius ≤ radius)
    (sequence : ℕ → smoothGenerators (interior (endChart.outerTail radius)ᶜ))
    (classes : ℕ → Lp ℝ 2 data.volume) (limit : Lp ℝ 2 data.volume)
    (hclasses : ∀ index, (classes index : M → ℝ) =ᵐ[data.volume] (sequence index : M → ℝ))
    (hvalueLimit : Tendsto classes atTop (𝓝 limit))
    (henergy : Tendsto (fun index => ∫ point,
      data.tangentNorm point (data.gradient (sequence index) point) ^ 2 ∂data.volume)
      atTop (𝓝 0)) : limit = 0 := by
  have hcompact : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)) :=
    (endChart.isCompact_compl_outerTail data hdecay hcore hradius).of_isClosed_subset
      isClosed_closure (closure_minimal interior_subset (endChart.outerTail_isOpen hradius).isClosed_compl)
  exact zero_L2_limit_of_vanishing_intrinsic_gradient_energy data endChart radius hradius
    hcompact sequence classes limit hclasses hvalueLimit henergy

end ManifoldMixedGraph

end JSPPenrose

end
