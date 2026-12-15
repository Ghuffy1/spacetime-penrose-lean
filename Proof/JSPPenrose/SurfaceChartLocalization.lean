module

public import JSPPenrose.SurfaceCoordinateTestLift
public import JSPPenrose.ChartLpTransfer
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
Actual compact surface charts supply measurable inverse pullbacks with
finite L2 bounds, and smooth cutoffs equal to one on smaller balls.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Classical ContDiff ENNReal Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
local instance : MeasurableSpace S := borel S
local instance : BorelSpace S := ⟨rfl⟩

def surfaceChartInverse (center : S) : SurfacePoint → S :=
  (extChartAt (𝓡 2) center).target.piecewise (extChartAt (𝓡 2) center).symm
    (fun _ => center)

theorem surfaceChartInverse_measurable (center : S) : Measurable (surfaceChartInverse center) :=
  (continuousOn_extChartAt_symm center).measurable_piecewise continuousOn_const
    (isOpen_extChartAt_target center).measurableSet

theorem surfaceChartInverse_of_mem_target (center : S) {coordinate : SurfacePoint}
    (hcoordinate : coordinate ∈ (extChartAt (𝓡 2) center).target) :
    surfaceChartInverse center coordinate = (extChartAt (𝓡 2) center).symm coordinate :=
  piecewise_eq_of_mem _ _ _ hcoordinate

theorem surfaceChartInverse_map_area (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) :
    Measure.map (surfaceChartInverse center) (surface.chartAreaMeasure data center) =
      (surface.inducedAreaMeasure data).restrict (extChartAt (𝓡 2) center).source := by
  have hcoordinate : AEMeasurable (extChartAt (𝓡 2) center)
      ((surface.inducedAreaMeasure data).restrict (extChartAt (𝓡 2) center).source) :=
    (continuousOn_extChartAt center).aemeasurable (isOpen_extChartAt_source center).measurableSet
  have hcomposition : surfaceChartInverse center ∘ (extChartAt (𝓡 2) center)
      =ᵐ[(surface.inducedAreaMeasure data).restrict (extChartAt (𝓡 2) center).source] id := by
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_source center).measurableSet] with point hpoint
    change surfaceChartInverse center ((extChartAt (𝓡 2) center) point) = point
    rw [surfaceChartInverse_of_mem_target center ((extChartAt (𝓡 2) center).map_source hpoint),
      (extChartAt (𝓡 2) center).left_inv hpoint]
  rw [chartAreaMeasure, AEMeasurable.map_map_of_aemeasurable
    (surfaceChartInverse_measurable center).aemeasurable hcoordinate,
    Measure.map_congr hcomposition, Measure.map_id]

theorem exists_surfaceChartInverse_domination (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (compact : Set SurfacePoint)
    (hcompact : IsCompact compact) (hnonempty : compact.Nonempty)
    (htarget : compact ⊆ (extChartAt (𝓡 2) center).target) :
    ∃ bound : ℝ≥0∞, bound ≠ ⊤ ∧
      Measure.map (surfaceChartInverse center) (volume.restrict compact) ≤
        bound • surface.inducedAreaMeasure data := by
  have hdensity : ContinuousOn (surface.chartAreaDensity data center) compact :=
    fun _ hpoint => (surface.chartAreaDensity_contDiffAt data center
      (htarget hpoint)).continuousAt.continuousWithinAt
  obtain ⟨minimumPoint, hminimumPoint, hminimum⟩ := hcompact.exists_isMinOn hnonempty hdensity
  let minimum := surface.chartAreaDensity data center minimumPoint
  have hminimumPositive : 0 < minimum := surface.chartAreaDensity_pos data center (htarget hminimumPoint)
  let bound := ENNReal.ofReal (minimum⁻¹)
  have hbound : bound ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdomination : volume.restrict compact ≤ bound • surface.chartAreaMeasure data center := by
    apply Measure.le_iff.mpr
    intro measurable hmeasurable
    have hselected := hmeasurable.inter hcompact.measurableSet
    calc
      (volume.restrict compact) measurable = ∫⁻ _ in measurable ∩ compact, (1 : ℝ≥0∞) := by
        rw [Measure.restrict_apply hmeasurable, lintegral_const,
          Measure.restrict_apply MeasurableSet.univ]
        simp only [univ_inter, one_mul]
      _ ≤ ∫⁻ point in measurable ∩ compact,
          bound * ENNReal.ofReal (surface.chartAreaDensity data center point) := by
        apply setLIntegral_mono' hselected
        intro point hpoint
        have hscaled : (1 : ℝ) ≤ minimum⁻¹ * surface.chartAreaDensity data center point := by
          calc
            1 = minimum⁻¹ * minimum := (inv_mul_cancel₀ hminimumPositive.ne').symm
            _ ≤ minimum⁻¹ * surface.chartAreaDensity data center point :=
              mul_le_mul_of_nonneg_left (hminimum hpoint.2) (inv_nonneg.mpr hminimumPositive.le)
        have hreal := ENNReal.ofReal_le_ofReal hscaled
        simpa only [ENNReal.ofReal_one,
          ENNReal.ofReal_mul (inv_nonneg.mpr hminimumPositive.le)] using hreal
      _ = bound * ∫⁻ point in measurable ∩ compact,
          ENNReal.ofReal (surface.chartAreaDensity data center point) :=
        lintegral_const_mul' bound _ hbound
      _ ≤ bound * ∫⁻ point in measurable ∩ (extChartAt (𝓡 2) center).target,
          ENNReal.ofReal (surface.chartAreaDensity data center point) :=
        mul_le_mul_right (lintegral_mono_set (inter_subset_inter_right measurable htarget)) bound
      _ = (bound • surface.chartAreaMeasure data center) measurable := by
        rw [smul_apply, surface.chartAreaMeasure_eq data center,
          Measure.restrict_apply hmeasurable,
          withDensity_apply _ (hmeasurable.inter (isOpen_extChartAt_target center).measurableSet)]
        rfl
  refine ⟨bound, hbound, ?_⟩
  calc
    Measure.map (surfaceChartInverse center) (volume.restrict compact) ≤
        Measure.map (surfaceChartInverse center) (bound • surface.chartAreaMeasure data center) :=
      Measure.map_mono hdomination (surfaceChartInverse_measurable center)
    _ = bound • (surface.inducedAreaMeasure data).restrict (extChartAt (𝓡 2) center).source := by
      rw [Measure.map_smul bound (surfaceChartInverse_measurable center).aemeasurable,
        surface.surfaceChartInverse_map_area data center]
    _ ≤ bound • surface.inducedAreaMeasure data := smul_le_smul_left bound Measure.restrict_le_self

theorem aestronglyMeasurable_surface_source_pullback (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S)
    (source : Lp ℝ 2 (surface.inducedAreaMeasure data)) :
    AEStronglyMeasurable ((source : S → ℝ) ∘ (extChartAt (𝓡 2) center).symm)
      (surface.chartAreaMeasure data center) := by
  have hquasi : QuasiMeasurePreserving (surfaceChartInverse center)
      (surface.chartAreaMeasure data center) (surface.inducedAreaMeasure data) := by
    refine ⟨(surfaceChartInverse_measurable center).aemeasurable, ?_⟩
    rw [surface.surfaceChartInverse_map_area data center]
    exact Measure.restrict_le_self.absolutelyContinuous
  have htarget : ∀ᵐ point ∂surface.chartAreaMeasure data center,
      point ∈ (extChartAt (𝓡 2) center).target := by
    rw [surface.chartAreaMeasure_eq data center]
    exact ae_restrict_mem (isOpen_extChartAt_target center).measurableSet
  apply (Lp.memLp source).aestronglyMeasurable.comp_quasiMeasurePreserving hquasi |>.congr
  filter_upwards [htarget] with point hpoint
  change source (surfaceChartInverse center point) = source ((extChartAt (𝓡 2) center).symm point)
  rw [surfaceChartInverse_of_mem_target center hpoint]

theorem integral_surfaceTestLift (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (source : Lp ℝ 2 (surface.inducedAreaMeasure data))
    (test : SurfacePoint → ℝ) (htest : Continuous test) :
    (∫ point, source point * surfaceTestLift center test point ∂surface.inducedAreaMeasure data) =
      ∫ coordinate in (extChartAt (𝓡 2) center).target,
        surface.chartAreaDensity data center coordinate *
          source ((extChartAt (𝓡 2) center).symm coordinate) * test coordinate := by
  have hzero : ∀ point, point ∉ (extChartAt (𝓡 2) center).source →
      source point * surfaceTestLift center test point = 0 := by
    intro point hpoint
    simp only [surfaceTestLift, indicator_of_notMem hpoint, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  calc
    _ = ∫ point in (extChartAt (𝓡 2) center).source,
        (fun coordinate => source ((extChartAt (𝓡 2) center).symm coordinate) * test coordinate)
          ((extChartAt (𝓡 2) center) point) ∂surface.inducedAreaMeasure data := by
      apply setIntegral_congr_fun (isOpen_extChartAt_source center).measurableSet
      intro point hpoint
      change source point * surfaceTestLift center test point =
        source ((extChartAt (𝓡 2) center).symm ((extChartAt (𝓡 2) center) point)) *
          test ((extChartAt (𝓡 2) center) point)
      rw [(extChartAt (𝓡 2) center).left_inv hpoint, surfaceTestLift_eq_on_source center test hpoint]
    _ = ∫ coordinate in (extChartAt (𝓡 2) center).target,
        surface.chartAreaDensity data center coordinate *
          (source ((extChartAt (𝓡 2) center).symm coordinate) * test coordinate) :=
      surface.integral_chartAreaDensity data center _
        ((surface.aestronglyMeasurable_surface_source_pullback data center source).mul
          htest.aestronglyMeasurable)
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => (mul_assoc _ _ _).symm

theorem exists_surfaceChart_cutoff [CompactSpace S] (center : S) (base : SurfacePoint)
    (innerRadius outerRadius : ℝ) (hinner : 0 < innerRadius) (hradii : innerRadius < outerRadius)
    (htarget : closedBall base outerRadius ⊆ (extChartAt (𝓡 2) center).target) :
    ∃ cutoff : SurfaceEnergy.smoothFunctions S,
      tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source ∧
      (∀ coordinate ∈ closedBall base innerRadius,
        (cutoff : S → ℝ) ((extChartAt (𝓡 2) center).symm coordinate) = 1) ∧
      (extChartAt (𝓡 2) center) '' tsupport (cutoff : S → ℝ) ⊆ closedBall base outerRadius := by
  let bump : ContDiffBump base :=
    { rIn := innerRadius, rOut := outerRadius, rIn_pos := hinner, rIn_lt_rOut := hradii }
  have hbumpTarget : tsupport (bump : SurfacePoint → ℝ) ⊆ (extChartAt (𝓡 2) center).target := by
    rw [bump.tsupport_eq]
    exact htarget
  let cutoff := surfaceTestGenerator center bump bump.contDiff bump.hasCompactSupport hbumpTarget
  refine ⟨cutoff, surfaceTestLift_tsupport_subset_source center bump bump.hasCompactSupport hbumpTarget,
    ?_, ?_⟩
  · intro coordinate hcoordinate
    change surfaceTestLift center bump ((extChartAt (𝓡 2) center).symm coordinate) = 1
    rw [surfaceTestLift_pullback center bump (htarget (closedBall_subset_closedBall hradii.le hcoordinate))]
    exact bump.one_of_mem_closedBall hcoordinate
  · rintro _ ⟨point, hpoint, rfl⟩
    obtain ⟨coordinate, hcoordinate, rfl⟩ :=
      surfaceTestLift_tsupport_subset center bump bump.hasCompactSupport hbumpTarget hpoint
    rw [(extChartAt (𝓡 2) center).right_inv (hbumpTarget hcoordinate)]
    simpa only [bump.tsupport_eq] using hcoordinate

end

end JSPPenrose.EmbeddedSurface
