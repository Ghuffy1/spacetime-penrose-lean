module

public import JSPPenrose.LocalCoordinateVolumeFormula
public import JSPPenrose.CoordinateTestLift
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
A compact coordinate ball in any smooth interior chart has a globally
measurable inverse with finite measure domination. A coordinate bump
lifts to a compactly supported smooth manifold cutoff that equals one
on a smaller coordinate ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance compactLocalizationMeasurableSpace : MeasurableSpace M := borel M
local instance compactLocalizationBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_compact_inverse_domination
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (compact : Set SpatialPoint) (hcompact : IsCompact compact)
    (hnonempty : compact.Nonempty) (htarget : compact ⊆ chart.chart.target) :
    ∃ inverse : SpatialPoint → M, Measurable inverse ∧
      EqOn inverse chart.chart.symm chart.chart.target ∧
      ∃ measureBound : ℝ≥0∞, measureBound ≠ ⊤ ∧
        Measure.map inverse (volume.restrict compact) ≤ measureBound • data.volume := by
  classical
  let inverse : SpatialPoint → M := chart.chart.target.piecewise chart.chart.symm
    (fun _ => chart.chart.symm 0)
  have hinverse : Measurable inverse :=
    chart.chart.continuousOn_symm.measurable_piecewise continuousOn_const
      chart.chart.open_target.measurableSet
  have hinverseEq : EqOn inverse chart.chart.symm chart.chart.target := by
    intro point hpoint
    exact piecewise_eq_of_mem _ _ _ hpoint
  obtain ⟨minimumPoint, hminimumPoint, hminimum⟩ := hcompact.exists_isMinOn hnonempty
    ((chart.volumeDensity_continuousOn data).mono htarget)
  let minimum := chart.volumeDensity data minimumPoint
  have hminimumPositive : 0 < minimum := chart.volumeDensity_pos data (htarget hminimumPoint)
  let bound := ENNReal.ofReal (minimum⁻¹)
  have hbound : bound ≠ ⊤ := ENNReal.ofReal_ne_top
  let coordinateMeasure := chart.coordinateVolume data
  have hdomination : volume.restrict compact ≤ bound • coordinateMeasure := by
    apply Measure.le_iff.mpr
    intro measurable hmeasurable
    have hselected : MeasurableSet (measurable ∩ compact) := hmeasurable.inter hcompact.measurableSet
    calc
      (volume.restrict compact) measurable = ∫⁻ _ in measurable ∩ compact, (1 : ℝ≥0∞) := by
        rw [Measure.restrict_apply hmeasurable, lintegral_const, Measure.restrict_apply MeasurableSet.univ]
        simp only [univ_inter, one_mul]
      _ ≤ ∫⁻ point in measurable ∩ compact,
          bound * ENNReal.ofReal (chart.volumeDensity data point) := by
        apply setLIntegral_mono' hselected
        intro point hpoint
        have hmin : minimum ≤ chart.volumeDensity data point := hminimum hpoint.2
        have hscaled : (1 : ℝ) ≤ minimum⁻¹ * chart.volumeDensity data point := by
          calc
            1 = minimum⁻¹ * minimum := (inv_mul_cancel₀ hminimumPositive.ne').symm
            _ ≤ minimum⁻¹ * chart.volumeDensity data point :=
              mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr hminimumPositive.le)
        have hreal := ENNReal.ofReal_le_ofReal hscaled
        simpa only [ENNReal.ofReal_one, ENNReal.ofReal_mul (inv_nonneg.mpr hminimumPositive.le)] using hreal
      _ = bound * ∫⁻ point in measurable ∩ compact,
          ENNReal.ofReal (chart.volumeDensity data point) :=
        lintegral_const_mul' bound _ hbound
      _ ≤ bound * ∫⁻ point in measurable ∩ chart.chart.target,
          ENNReal.ofReal (chart.volumeDensity data point) := by
        exact mul_le_mul_right (lintegral_mono_set (inter_subset_inter_right measurable htarget)) bound
      _ = (bound • coordinateMeasure) measurable := by
        dsimp only [coordinateMeasure]
        rw [smul_apply, chart.coordinateVolume_eq data hinterior, Measure.restrict_apply hmeasurable,
          withDensity_apply _ (hmeasurable.inter chart.chart.open_target.measurableSet)] <;> rfl
  have hcoordinate : AEMeasurable chart.chart (data.volume.restrict chart.chart.source) :=
    chart.chart.continuousOn.aemeasurable chart.chart.open_source.measurableSet
  have hcomposition : inverse ∘ chart.chart =ᵐ[data.volume.restrict chart.chart.source] id := by
    filter_upwards [ae_restrict_mem chart.chart.open_source.measurableSet] with point hpoint
    change inverse (chart.chart point) = point
    rw [hinverseEq (chart.chart.map_source hpoint), chart.chart.left_inv hpoint]
  have hmap : Measure.map inverse coordinateMeasure = data.volume.restrict chart.chart.source := by
    dsimp only [coordinateMeasure]
    rw [coordinateVolume,
      AEMeasurable.map_map_of_aemeasurable hinverse.aemeasurable hcoordinate,
      Measure.map_congr hcomposition, Measure.map_id]
  refine ⟨inverse, hinverse, hinverseEq, bound, hbound, ?_⟩
  calc
    Measure.map inverse (volume.restrict compact) ≤ Measure.map inverse (bound • coordinateMeasure) :=
      Measure.map_mono hdomination hinverse
    _ = bound • data.volume.restrict chart.chart.source := by
      rw [Measure.map_smul bound hinverse.aemeasurable, hmap]
    _ ≤ bound • data.volume := smul_le_smul_left bound Measure.restrict_le_self

theorem exists_compact_chart_cutoff
    (chart : SmoothCoordinateChart M) (base : SpatialPoint)
    (innerRadius outerRadius : ℝ) (hinner : 0 < innerRadius)
    (hradii : innerRadius < outerRadius)
    (htarget : closedBall base outerRadius ⊆ chart.chart.target) :
    ∃ cutoff : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff ∧ HasCompactSupport cutoff ∧
      tsupport cutoff ⊆ chart.chart.source ∧
      chart.chart '' tsupport cutoff ⊆ closedBall base outerRadius ∧
      (∀ point ∈ closedBall base innerRadius, cutoff (chart.chart.symm point) = 1) ∧
      ∀ point, cutoff point ∈ Icc (0 : ℝ) 1 := by
  let bump : ContDiffBump base :=
    { rIn := innerRadius, rOut := outerRadius, rIn_pos := hinner, rIn_lt_rOut := hradii }
  have hbumpTarget : tsupport bump ⊆ chart.chart.target := by
    rw [bump.tsupport_eq]
    exact htarget
  let cutoff := chart.coordinateTestLift bump
  have hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff :=
    chart.coordinateTestLift_contMDiff bump bump.contDiff bump.hasCompactSupport hbumpTarget
  have hsupport : tsupport cutoff ⊆ chart.chart.symm '' tsupport bump :=
    chart.coordinateTestLift_tsupport_subset bump bump.hasCompactSupport hbumpTarget
  have hsource : tsupport cutoff ⊆ chart.chart.source := by
    intro point hpoint
    obtain ⟨coordinate, hcoordinate, rfl⟩ := hsupport hpoint
    exact chart.chart.map_target (hbumpTarget hcoordinate)
  have hcoordinates : chart.chart '' tsupport cutoff ⊆ closedBall base outerRadius := by
    rintro point ⟨original, horiginal, rfl⟩
    obtain ⟨coordinate, hcoordinate, rfl⟩ := hsupport horiginal
    rw [chart.chart.right_inv (hbumpTarget hcoordinate)]
    simpa only [bump.tsupport_eq] using hcoordinate
  refine ⟨cutoff, hsmooth,
    chart.coordinateTestLift_hasCompactSupport bump bump.hasCompactSupport hbumpTarget,
    hsource, hcoordinates, ?_, ?_⟩
  · intro point hpoint
    have hpointTarget : point ∈ chart.chart.target :=
      htarget (closedBall_subset_closedBall hradii.le hpoint)
    rw [show cutoff = chart.coordinateTestLift bump from rfl,
      chart.coordinateTestLift_pullback bump hpointTarget]
    exact bump.one_of_mem_closedBall hpoint
  · intro point
    by_cases hpoint : point ∈ chart.chart.source
    · rw [show cutoff = chart.coordinateTestLift bump from rfl,
        chart.coordinateTestLift_eq_on_source bump hpoint, Function.comp_apply]
      exact ⟨bump.nonneg, bump.le_one⟩
    · change chart.chart.source.indicator (bump ∘ chart.chart) point ∈ Icc (0 : ℝ) 1
      rw [indicator_of_notMem hpoint]
      exact ⟨le_rfl, zero_le_one⟩

end

end JSPPenrose.SmoothCoordinateChart
