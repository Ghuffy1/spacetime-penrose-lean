module

public import WeakPenrose.BochnerChartJet
public import WeakPenrose.LocalBochnerSmoothing
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology

private theorem finiteDimensional_continuousLinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] : FiniteDimensional ℝ (E →L[ℝ] F) :=
  FiniteDimensional.of_injective (ContinuousLinearMap.coeLM ℝ : (E →L[ℝ] F) →ₗ[ℝ] E →ₗ[ℝ] F)
    (fun _ _ h => ContinuousLinearMap.ext fun x => LinearMap.congr_fun h x)

private theorem bochnerJet_dist_eq_norm (x y : BochnerJet) : dist x y = ‖x - y‖ := by
  unfold BochnerJet at x y ⊢
  exact dist_eq_norm x y

private theorem bochnerJet_sub_zero (x : BochnerJet) : x - 0 = x := by
  unfold BochnerJet at x ⊢
  exact sub_zero x

private theorem bochnerJet_sub_add_cancel (x y : BochnerJet) : x - y + y = x := by
  unfold BochnerJet at x y ⊢
  exact sub_add_cancel x y

theorem bochnerJet_continuousOn {region : Set SpatialPoint} (hregion : IsOpen region)
    {function test : SpatialPoint → ℝ} (hfunction : ContDiffOn ℝ 2 function region)
    (htest : ContDiffOn ℝ 1 test region) :
    ContinuousOn (bochnerJet function test) region := by
  intro point hp
  have hfirst : ContDiffAt ℝ 1 (fderiv ℝ function) point :=
    (hfunction.contDiffAt (hregion.mem_nhds hp)).fderiv_right (by norm_num)
  have hsecond : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ function)) point :=
    hfirst.fderiv_right (by norm_num)
  have htestAt := htest.contDiffAt (hregion.mem_nhds hp)
  have htestFirst : ContDiffAt ℝ 0 (fderiv ℝ test) point :=
    htestAt.fderiv_right (by norm_num)
  exact (hfirst.continuousAt.prodMk
    (hsecond.continuousAt.prodMk (htestAt.continuousAt.prodMk htestFirst.continuousAt))).continuousWithinAt

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] in
theorem continuousOn_chartJetIntegrand
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {region : Set SpatialPoint} (htarget : region ⊆ chart.chart.target)
    {jet : SpatialPoint → BochnerJet} (hjet : ContinuousOn jet region) :
    ContinuousOn (fun point => bochnerJetIntegrand
      (chart.metricInCoordinates data) (chart.volumeDensity data) (point, jet point)) region := by
  intro point hp
  have h := bochnerJetIntegrand_contDiffAt (input := (point, jet point))
    (chart.metricInCoordinates_contDiffAt data (htarget hp))
    (chart.metricInCoordinates_posDef data (htarget hp)).det_pos.ne'
    (chart.volumeDensity_contDiffAt data (htarget hp))
  have hpair : ContinuousWithinAt (fun q => (q, jet q)) region point :=
    continuousWithinAt_id.prodMk (hjet point hp)
  exact h.continuousAt.comp_continuousWithinAt (f := fun q => (q, jet q)) hpair

private theorem integral_volumeDensity_on_compact_chart
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    {region : Set SpatialPoint} (hregion : IsCompact region) (htarget : region ⊆ chart.chart.target)
    (function : M → ℝ) (hfunction : ContinuousOn (function ∘ chart.chart.symm) region) :
    (∫ point in chart.chart.symm '' region, function point ∂data.volume) =
      ∫ point in region, chart.volumeDensity data point * function (chart.chart.symm point) := by
  let pullback := function ∘ chart.chart.symm
  let image := chart.chart.symm '' region
  have himage : IsCompact image :=
    hregion.image_of_continuousOn (chart.chart.continuousOn_symm.mono htarget)
  have himageSource : image ⊆ chart.chart.source := by
    rintro _ ⟨point, hp, rfl⟩
    exact chart.chart.map_target (htarget hp)
  have hmeas : AEStronglyMeasurable (region.indicator pullback) (chart.coordinateVolume data) :=
    (aestronglyMeasurable_indicator_iff hregion.measurableSet).2
      (hfunction.aestronglyMeasurable hregion.measurableSet)
  have h := chart.integral_volumeDensity data hinterior (region.indicator pullback) hmeas
  have hpull (point : M) (hp : point ∈ chart.chart.source) :
      region.indicator pullback (chart.chart point) = image.indicator function point := by
    by_cases hm : chart.chart point ∈ region
    · have hmember : point ∈ image := ⟨chart.chart point, hm, chart.chart.left_inv hp⟩
      simp only [indicator_of_mem hm, indicator_of_mem hmember, pullback, Function.comp_apply,
        chart.chart.left_inv hp]
    · have hnotMember : point ∉ image := by
        rintro ⟨coordinate, hc, rfl⟩
        exact hm (by simpa only [chart.chart.right_inv (htarget hc)] using hc)
      simp only [indicator_of_notMem hm, indicator_of_notMem hnotMember]
  have hleft : (∫ point in chart.chart.source,
      region.indicator pullback (chart.chart point) ∂data.volume) =
        ∫ point in image, function point ∂data.volume := by
    calc
      _ = ∫ point in chart.chart.source, image.indicator function point ∂data.volume :=
        setIntegral_congr_fun chart.chart.open_source.measurableSet hpull
      _ = ∫ point in chart.chart.source ∩ image, function point ∂data.volume :=
        setIntegral_indicator himage.measurableSet
      _ = _ := by rw [inter_eq_right.mpr himageSource]
  have hright : (fun point => chart.volumeDensity data point * region.indicator pullback point) =
      region.indicator (fun point => chart.volumeDensity data point * pullback point) := by
    funext point
    by_cases hp : point ∈ region <;> simp [hp]
  rw [hleft, hright, setIntegral_indicator hregion.measurableSet, inter_eq_right.mpr htarget] at h
  exact h

private theorem integral_bochnerJet_smooth_on_compact
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    {region : Set SpatialPoint} (hregion : IsCompact region) (htarget : region ⊆ chart.chart.target)
    {function test : SpatialPoint → ℝ}
    (hfunction : ContDiff ℝ ∞ function) (hfunctionCompact : HasCompactSupport function)
    (hfunctionInside : tsupport function ⊆ chart.chart.target)
    (htest : ContDiff ℝ ∞ test) (htestInside : tsupport test ⊆ region) :
    (∫ point in region, bochnerJetIntegrand
      (chart.metricInCoordinates data) (chart.volumeDensity data) (point, bochnerJet function test point)) = 0 := by
  let liftFunction := chart.coordinateTestLift function
  let liftTest := chart.coordinateTestLift test
  let onManifold := data.bochnerGreenIntegrand liftFunction liftTest
  let onChart := fun point => bochnerJetIntegrand
    (chart.metricInCoordinates data) (chart.volumeDensity data) (point, bochnerJet function test point)
  have htestCompact : HasCompactSupport test :=
    hregion.of_isClosed_subset isClosed_closure htestInside
  have hfunctionLift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ liftFunction :=
    chart.coordinateTestLift_contMDiff function hfunction hfunctionCompact hfunctionInside
  have htestLift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ liftTest :=
    chart.coordinateTestLift_contMDiff test htest htestCompact (htestInside.trans htarget)
  have hpoint (point : SpatialPoint) (hp : point ∈ chart.chart.target) :
      chart.volumeDensity data point * onManifold (chart.chart.symm point) = onChart point := by
    have h := chart.bochnerGreenIntegrand_eq_jetIntegrand data liftFunction liftTest hp
      ((hfunctionLift _).of_le (by norm_num)) (htestLift.mdifferentiableAt (by simp))
    have hfGerm : liftFunction ∘ chart.chart.symm =ᶠ[𝓝 point] function :=
      chart.coordinateTestLift_pullback_eventuallyEq function hp
    have htGerm : liftTest ∘ chart.chart.symm =ᶠ[𝓝 point] test :=
      chart.coordinateTestLift_pullback_eventuallyEq test hp
    simpa only [onManifold, onChart, bochnerJet, hfGerm.fderiv_eq,
      (hfGerm.fderiv (𝕜 := ℝ)).fderiv_eq, htGerm.fderiv_eq, htGerm.eq_of_nhds] using h
  have hjets := bochnerJet_continuousOn chart.chart.open_target
    ((hfunction.of_le (by norm_num : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn)
    ((htest.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn)
  have hcontinuous : ContinuousOn onChart region :=
    continuousOn_chartJetIntegrand chart data htarget (hjets.mono htarget)
  have hmanifoldContinuous : ContinuousOn (onManifold ∘ chart.chart.symm) region := by
    refine (hcontinuous.div ((chart.volumeDensity_continuousOn data).mono htarget)
      (fun point hp => (chart.volumeDensity_pos data (htarget hp)).ne')).congr ?_
    intro point hp
    change onManifold (chart.chart.symm point) = onChart point / chart.volumeDensity data point
    rw [← hpoint point (htarget hp), mul_comm, mul_div_cancel_right₀ _
      (chart.volumeDensity_pos data (htarget hp)).ne']
  have hchange := integral_volumeDensity_on_compact_chart chart data hinterior hregion htarget
    onManifold hmanifoldContinuous
  have hzero : (∫ point in chart.chart.symm '' region, onManifold point ∂data.volume) = 0 := by
    apply (data.integral_bochnerGreenIntegrand_on_compact_eq_zero_of_smooth chart hinterior
      liftFunction liftTest hfunctionLift htestLift
      (hregion.image_of_continuousOn (chart.chart.continuousOn_symm.mono htarget))
      (by rintro _ ⟨p, hp, rfl⟩; exact chart.chart.map_target (htarget hp))
      ((chart.coordinateTestLift_tsupport_subset test htestCompact (htestInside.trans htarget)).trans
        (image_mono htestInside))).2
  calc
    _ = ∫ point in region, chart.volumeDensity data point * onManifold (chart.chart.symm point) :=
      setIntegral_congr_fun hregion.measurableSet (fun point hp => (hpoint point (htarget hp)).symm)
    _ = _ := hchange.symm.trans hzero

/-- The weak Bochner identity in an interior chart with the actual metric
density, valid for a twice continuously differentiable potential and a
once continuously differentiable compactly supported test. -/
theorem integral_bochnerJet_on_open_eq_zero
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    {region : Set SpatialPoint} (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    {function test : SpatialPoint → ℝ} (hfunction : ContDiffOn ℝ 2 function region)
    (htest : ContDiffOn ℝ 1 test region) (htestCompact : HasCompactSupport test)
    (htestInside : tsupport test ⊆ region) :
    (∫ point in region, bochnerJetIntegrand
      (chart.metricInCoordinates data) (chart.volumeDensity data) (point, bochnerJet function test point)) = 0 := by
  let integrand := bochnerJetIntegrand (chart.metricInCoordinates data) (chart.volumeDensity data)
  let jet := bochnerJet function test
  let value := fun point => integrand (point, jet point)
  obtain ⟨cutoff, hcutoff, hcutoffCompact, hcutoffInside, hcutoffOne⟩ :=
    exists_smooth_cutoff_on_compact htestCompact hregion htestInside
  let compact := tsupport cutoff
  have hcompact : IsCompact compact := hcutoffCompact
  have hcompactTarget := hcutoffInside.trans htarget
  have htestSupport : tsupport test ⊆ compact := by
    intro point hp
    apply subset_tsupport cutoff
    change cutoff point ≠ 0
    rw [(hcutoffOne point hp).eq_of_nhds]
    exact one_ne_zero
  have htestGlobal := contDiff_of_contDiffOn_of_tsupport_subset hregion htest htestInside
  have hintersection : (∫ point in region, value point) = ∫ point in compact, value point := by
    have hzero : ∀ point ∉ compact, value point = 0 := by
      intro point hp
      have houtside : point ∉ tsupport test := fun h => hp (htestSupport h)
      simp [value, integrand, jet, bochnerJetIntegrand, bochnerJet,
        image_eq_zero_of_notMem_tsupport houtside, fderiv_of_notMem_tsupport ℝ houtside, jetGradient]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hp => hzero point
        (fun h => hp (hcutoffInside h)))]
  change (∫ point in region, value point) = 0
  rw [hintersection]
  have hjets : ContinuousOn jet compact :=
    (bochnerJet_continuousOn hregion hfunction htest).mono hcutoffInside
  have hvalue : ContinuousOn value compact :=
    continuousOn_chartJetIntegrand chart data hcompactTarget hjets
  obtain ⟨jetBound, hjetBound⟩ := hcompact.bddAbove_image (ContinuousOn.norm (f := jet) hjets)
  let radius := max 0 jetBound + 1
  let band := compact ×ˢ closedBall (0 : BochnerJet) radius
  have : FiniteDimensional ℝ (SpatialPoint →L[ℝ] ℝ) := finiteDimensional_continuousLinearMap
  have : FiniteDimensional ℝ (SpatialPoint →L[ℝ] (SpatialPoint →L[ℝ] ℝ)) :=
    finiteDimensional_continuousLinearMap
  have : ProperSpace (SpatialPoint →L[ℝ] ℝ) := FiniteDimensional.proper_real (SpatialPoint →L[ℝ] ℝ)
  have : ProperSpace (SpatialPoint →L[ℝ] (SpatialPoint →L[ℝ] ℝ)) :=
    FiniteDimensional.proper_real (SpatialPoint →L[ℝ] (SpatialPoint →L[ℝ] ℝ))
  have : ProperSpace BochnerJet := by
    unfold BochnerJet
    infer_instance
  have hband : IsCompact band := hcompact.prod (isCompact_closedBall (0 : BochnerJet) radius)
  have hjoint : ContinuousOn integrand band := by
    intro z hz
    have hp := hcompactTarget hz.1
    exact (bochnerJetIntegrand_contDiffAt (input := z) (chart.metricInCoordinates_contDiffAt data hp)
      (chart.metricInCoordinates_posDef data hp).det_pos.ne'
      (chart.volumeDensity_contDiffAt data hp)).continuousAt.continuousWithinAt
  have hbase (point : SpatialPoint) (hp : point ∈ compact) :
      ‖jet point‖ ≤ max 0 jetBound :=
    (hjetBound ⟨point, hp, rfl⟩).trans (le_max_right _ _)
  have hsmall (error : ℝ) (herror : 0 < error) :
      ‖∫ point in compact, value point‖ ≤ (volume : Measure SpatialPoint).real compact * error := by
    have huniform : UniformContinuousOn integrand band :=
      hband.uniformContinuousOn_of_continuous (f := integrand) hjoint
    obtain ⟨δ, hδ, hclose⟩ := (Metric.uniformContinuousOn_iff (f := integrand)).mp huniform error herror
    let tolerance := min 1 δ
    have htolerance : 0 < tolerance := lt_min zero_lt_one hδ
    obtain ⟨smoothFunction, hsf, hsfCompact, hsfInside, hsfClose⟩ :=
      exists_smooth_local_C2_approximation hcompact hregion hcutoffInside hfunction htolerance
    obtain ⟨smoothTest, hst, hstInside, hstValue, hstFirst⟩ := exists_smooth_test_approximation
      htestGlobal htestCompact hcutoff hcutoffCompact
      (fun point hp => (hcutoffOne point hp).eq_of_nhds) htolerance
    let smoothJet := bochnerJet smoothFunction smoothTest
    let smoothValue := fun point => integrand (point, smoothJet point)
    have hsmoothZero : (∫ point in compact, smoothValue point) = 0 :=
      integral_bochnerJet_smooth_on_compact chart data hinterior hcompact hcompactTarget
        hsf hsfCompact (hsfInside.trans htarget) hst hstInside
    have hsmoothContinuous : ContinuousOn smoothValue compact :=
      continuousOn_chartJetIntegrand chart data hcompactTarget
        ((bochnerJet_continuousOn isOpen_univ
          ((hsf.of_le (by norm_num : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn)
          ((hst.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn)).mono (subset_univ _))
    have hdifference (point : SpatialPoint) (hp : point ∈ compact) :
        ‖smoothJet point - jet point‖ < tolerance := by
      simp only [smoothJet, jet, bochnerJet, Prod.mk_sub_mk, Prod.norm_def, max_lt_iff]
      exact ⟨(hsfClose point hp).2.1, (hsfClose point hp).2.2, hstValue point, hstFirst point⟩
    have hpointwise (point : SpatialPoint) (hp : point ∈ compact) :
        ‖value point - smoothValue point‖ ≤ error := by
      have ha : (point, jet point) ∈ band := by
        refine ⟨hp, mem_closedBall.mpr ?_⟩
        change dist (jet point) 0 ≤ radius
        rw [bochnerJet_dist_eq_norm, bochnerJet_sub_zero]
        exact (hbase point hp).trans (le_add_of_nonneg_right zero_le_one)
      have hb : (point, smoothJet point) ∈ band := by
        refine ⟨hp, mem_closedBall.mpr ?_⟩
        change dist (smoothJet point) 0 ≤ radius
        rw [bochnerJet_dist_eq_norm, bochnerJet_sub_zero]
        have h := norm_add_le (smoothJet point - jet point) (jet point)
        rw [bochnerJet_sub_add_cancel] at h
        exact h.trans (by
          have hdiff := (hdifference point hp).le.trans (min_le_left 1 δ)
          dsimp only [radius]
          linarith only [hdiff, hbase point hp])
      have hc : dist (point, jet point) (point, smoothJet point) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        change dist (jet point) (smoothJet point) < δ
        rw [dist_comm (jet point), bochnerJet_dist_eq_norm]
        exact (hdifference point hp).trans_le (min_le_right 1 δ)
      have hh : ‖value point - smoothValue point‖ < error := by
        simpa only [value, smoothValue, dist_eq_norm] using hclose _ ha _ hb hc
      exact hh.le
    have h := norm_setIntegral_le_of_norm_le_const (hcompact.measure_lt_top (μ := volume)) hpointwise
    rw [integral_sub (hvalue.integrableOn_compact (μ := volume) hcompact)
      (hsmoothContinuous.integrableOn_compact (μ := volume) hcompact), hsmoothZero, sub_zero] at h
    simpa only [mul_comm error] using h
  by_contra! hnonzero
  have hpositive : 0 < ‖∫ point in compact, value point‖ := norm_pos_iff.mpr hnonzero
  have hmeasure : 0 ≤ (volume : Measure SpatialPoint).real compact := ENNReal.toReal_nonneg
  let error := ‖∫ point in compact, value point‖ / ((volume : Measure SpatialPoint).real compact + 1)
  have herror : 0 < error := div_pos hpositive (by positivity)
  have hless : (volume : Measure SpatialPoint).real compact * error <
      ‖∫ point in compact, value point‖ := by
    dsimp only [error]
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith only [hpositive])
  exact (not_le_of_gt hless) (hsmall error herror)

end

end JSPPenrose.SmoothCoordinateChart
