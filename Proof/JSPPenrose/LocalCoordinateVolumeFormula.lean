module

public import JSPPenrose.LocalCoordinateVolumeDensity
public import JSPPenrose.NormalizedVolume
public import JSPPenrose.NormDetJacobian
public import JSPPenrose.LocalMeasureComparison

/-!
The nonlinear change-of-volume formula for a smooth Euclidean chart whose
source lies in the manifold interior.
The argument uses normalized local charts, the Euclidean Jacobian theorem,
and a countable disjoint refinement of the local comparison neighborhoods.
-/

@[expose] public section

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ENNReal NNReal Manifold ContDiff Topology

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The inverse chart read in the fixed metric tangent space at a chosen center. -/
def normalizedTransition (chart : SmoothCoordinateChart M) (center : SpatialPoint)
    (z : SpatialPoint) : SpatialTangent (chart.chart.symm center) :=
  RiemannianVolume.normalizedChart (I := 𝓡∂ 3) (chart.chart.symm center)
    (chart.chart.symm z)

set_option backward.isDefEq.respectTransparency false in
theorem normalizedTransition_smoothAt (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (center : SpatialPoint) {z : SpatialPoint}
    (hz : z ∈ chart.chart.target)
    (hchart : chart.chart.symm z ∈ (extChartAt (𝓡∂ 3) (chart.chart.symm center)).source) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    ContDiffAt ℝ 1 (chart.normalizedTransition center) z := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hchartSmooth := RiemannianVolume.normalizedChart_smoothAt
    (I := 𝓡∂ 3) (chart.chart.symm center) hchart
  have hinverse : ContMDiffAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) 1 chart.chart.symm z :=
    (chart.inverse_smooth.contMDiffAt (chart.chart.open_target.mem_nhds hz)).of_le (by simp)
  exact (hchartSmooth.comp z hinverse).contDiffAt

set_option backward.isDefEq.respectTransparency false in
theorem normalizedTransition_fderiv_self (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {center : SpatialPoint} (hc : center ∈ chart.chart.target) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    fderiv ℝ (chart.normalizedTransition center) center = chart.inverseDifferential center := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hnormal := (RiemannianVolume.normalizedChart_smoothAt (I := 𝓡∂ 3)
    (chart.chart.symm center) (mem_extChartAt_source (chart.chart.symm center))).mdifferentiableAt
    one_ne_zero
  have hinverse := chart.chart_differentiable.mdifferentiableAt_symm hc
  have h := mfderiv_comp center hnormal hinverse
  rw [RiemannianVolume.normalizedChart_mfderiv_self, ContinuousLinearMap.id_comp,
    mfderiv_eq_fderiv] at h
  convert! h using 1

set_option backward.isDefEq.respectTransparency false in
theorem normalizedTransition_normDet_self (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {center : SpatialPoint} (hc : center ∈ chart.chart.target) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    (fderiv ℝ (chart.normalizedTransition center) center).toLinearMap.normDet =
      chart.volumeDensity data center := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  rw [chart.normalizedTransition_fderiv_self data hc]
  exact chart.inverseDifferential_normDet data center

set_option backward.isDefEq.respectTransparency false in
theorem normalizedTransition_volume (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (center : SpatialPoint) {s : Set SpatialPoint}
    (hs : MeasurableSet s) (htarget : s ⊆ chart.chart.target)
    (hchart : chart.chart.symm '' s ⊆
      (extChartAt (𝓡∂ 3) (chart.chart.symm center)).source) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    letI : MeasurableSpace (SpatialTangent (chart.chart.symm center)) := borel _
    letI : BorelSpace (SpatialTangent (chart.chart.symm center)) := ⟨rfl⟩
    GeometricMeasure.ofDimension 3 (SpatialTangent (chart.chart.symm center))
        (chart.normalizedTransition center '' s) =
      ∫⁻ z in s, ENNReal.ofReal
        (fderiv ℝ (chart.normalizedTransition center) z).toLinearMap.normDet := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : MeasurableSpace (SpatialTangent (chart.chart.symm center)) := borel _
  let : BorelSpace (SpatialTangent (chart.chart.symm center)) := ⟨rfl⟩
  have hsmooth z hz := chart.normalizedTransition_smoothAt data center (htarget hz)
    (hchart ⟨z, hz, rfl⟩)
  have hinj : InjOn (chart.normalizedTransition center) s := by
    intro a ha b hb hab
    apply chart.chart.symm.injOn (htarget ha) (htarget hb)
    apply (extChartAt (𝓡∂ 3) (chart.chart.symm center)).injOn
      (hchart ⟨a, ha, rfl⟩) (hchart ⟨b, hb, rfl⟩)
    exact (RiemannianVolume.chartLinearEquiv (I := 𝓡∂ 3)
      (chart.chart.symm center)).symm.injective hab
  have h := GeometricMeasure.lintegral_normDet_eq_volume_image
    (show Module.finrank ℝ SpatialPoint =
      Module.finrank ℝ (SpatialTangent (chart.chart.symm center)) from rfl) hs
    (fun z hz => (hsmooth z hz).differentiableAt one_ne_zero |>.hasFDerivAt.hasFDerivWithinAt) hinj
  simpa only [SpatialPoint, finrank_euclideanSpace_fin] using h.symm

section MeasureFormula

variable [T2Space M]

local instance localCoordinateFormulaMeasurableSpace : MeasurableSpace M := borel M
local instance localCoordinateFormulaBorelSpace : BorelSpace M := ⟨rfl⟩

/-- Intrinsic volume pushed into the specified local chart. -/
def coordinateVolume (chart : SmoothCoordinateChart M) (data : SmoothInitialData M) :
    Measure SpatialPoint :=
  Measure.map chart.chart (data.volume.restrict chart.chart.source)

theorem coordinateVolume_apply (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {s : Set SpatialPoint} (hs : MeasurableSet s) (htarget : s ⊆ chart.chart.target) :
    chart.coordinateVolume data s = data.volume (chart.chart.symm '' s) := by
  rw [coordinateVolume, Measure.map_apply_of_aemeasurable
    (chart.chart.continuousOn.aemeasurable chart.chart.open_source.measurableSet) hs,
    Measure.restrict_apply' chart.chart.open_source.measurableSet, inter_comm]
  congr 1
  exact (chart.chart.toPartialEquiv.symm_image_eq_source_inter_preimage htarget).symm

set_option backward.isDefEq.respectTransparency false in
/-- Local comparison with the coordinate density has an error that tends to one. -/
theorem coordinateVolume_local_comparison (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    {center : SpatialPoint} (hc : center ∈ chart.chart.target)
    {factor : ℝ≥0} (hfactor : 1 < factor) :
    ∃ u ∈ 𝓝 center, u ⊆ chart.chart.target ∧ ∀ s, MeasurableSet s → s ⊆ u →
      chart.coordinateVolume data s ≤ (factor : ℝ≥0∞) ^ 4 *
        ((volume : Measure SpatialPoint).withDensity
          (fun z => ENNReal.ofReal (chart.volumeDensity data z))) s ∧
      ((volume : Measure SpatialPoint).withDensity
          (fun z => ENNReal.ofReal (chart.volumeDensity data z))) s ≤
        (factor : ℝ≥0∞) ^ 4 * chart.coordinateVolume data s := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := data.metricEMetricSpace
  let : MeasurableSpace (SpatialTangent (chart.chart.symm center)) := borel _
  let : BorelSpace (SpatialTangent (chart.chart.symm center)) := ⟨rfl⟩
  let j : SpatialPoint → ℝ := fun z =>
    (fderiv ℝ (chart.normalizedTransition center) z).toLinearMap.normDet
  have hj : ContinuousAt j center := GeometricMeasure.continuousAt_normDet_fderiv
    (chart.normalizedTransition_smoothAt data center hc
      (mem_extChartAt_source (chart.chart.symm center)))
  have hjvalue : j center = chart.volumeDensity data center :=
    chart.normalizedTransition_normDet_self data hc
  have hρ := (chart.volumeDensity_contDiffAt data hc).continuousAt
  have hρpos := chart.volumeDensity_pos data hc
  have hfactorReal : (1 : ℝ) < factor := by exact_mod_cast hfactor
  have hupper : ∀ᶠ z in 𝓝 center, j z < (factor : ℝ) * chart.volumeDensity data z :=
    hj.eventually_lt (continuousAt_const.mul hρ) (by rw [hjvalue]; nlinarith)
  have hlower : ∀ᶠ z in 𝓝 center, chart.volumeDensity data z < (factor : ℝ) * j z :=
    hρ.eventually_lt (continuousAt_const.mul hj) (by rw [hjvalue]; nlinarith)
  obtain ⟨v, hv, hsource, hcomparison⟩ := RiemannianVolume.normalizedChart_volume_comparison
    (I := 𝓡∂ 3) 3 (chart.chart.symm center)
    (hinterior _ (chart.chart.map_target hc)) hfactor
  have hpreimage : chart.chart.symm ⁻¹' v ∈ 𝓝 center :=
    (chart.inverse_smooth.contMDiffAt (chart.chart.open_target.mem_nhds hc)).continuousAt
      |>.preimage_mem_nhds hv
  let u := chart.chart.target ∩ chart.chart.symm ⁻¹' v ∩
    {z | j z < (factor : ℝ) * chart.volumeDensity data z} ∩
    {z | chart.volumeDensity data z < (factor : ℝ) * j z}
  have hu : u ∈ 𝓝 center :=
    inter_mem (inter_mem (inter_mem (chart.chart.open_target.mem_nhds hc) hpreimage) hupper)
      hlower
  refine ⟨u, hu, fun z hz => hz.1.1.1, ?_⟩
  intro s hs hsu
  have hstarget : s ⊆ chart.chart.target := fun z hz => (hsu hz).1.1.1
  have hsv : chart.chart.symm '' s ⊆ v := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hsu hz).1.1.2
  have hlinear := hcomparison (chart.chart.symm '' s) hsv
  have hchange := chart.normalizedTransition_volume data center hs hstarget (hsv.trans hsource)
  have himage : RiemannianVolume.normalizedChart (I := 𝓡∂ 3)
      (chart.chart.symm center) '' (chart.chart.symm '' s) =
        chart.normalizedTransition center '' s := by
    rw [image_image]
    rfl
  have hintrinsic : GeometricMeasure.ofDimension 3 M = data.volume := rfl
  rw [himage, hintrinsic, hchange] at hlinear
  change (∫⁻ z in s, ENNReal.ofReal (j z)) ≤
      (factor : ℝ≥0∞) ^ 3 * data.volume (chart.chart.symm '' s) ∧
    data.volume (chart.chart.symm '' s) ≤
      (factor : ℝ≥0∞) ^ 3 * ∫⁻ z in s, ENNReal.ofReal (j z) at hlinear
  have huppIntegral : (∫⁻ z in s, ENNReal.ofReal (j z)) ≤
      (factor : ℝ≥0∞) * ∫⁻ z in s, ENNReal.ofReal (chart.volumeDensity data z) := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply setLIntegral_mono' hs
    intro z hz
    have h := ENNReal.ofReal_le_ofReal (hsu hz).1.2.le
    rw [ENNReal.ofReal_mul (p := (factor : ℝ)) (q := chart.volumeDensity data z)
      (by positivity), ENNReal.ofReal_coe_nnreal] at h
    exact h
  have hlowIntegral : (∫⁻ z in s, ENNReal.ofReal (chart.volumeDensity data z)) ≤
      (factor : ℝ≥0∞) * ∫⁻ z in s, ENNReal.ofReal (j z) := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply setLIntegral_mono' hs
    intro z hz
    have h := ENNReal.ofReal_le_ofReal (hsu hz).2.le
    rw [ENNReal.ofReal_mul (p := (factor : ℝ)) (q := j z) (by positivity),
      ENNReal.ofReal_coe_nnreal] at h
    exact h
  rw [chart.coordinateVolume_apply data hs hstarget, withDensity_apply _ hs]
  constructor
  · calc
      data.volume (chart.chart.symm '' s)
          ≤ (factor : ℝ≥0∞) ^ 3 * ∫⁻ z in s, ENNReal.ofReal (j z) := hlinear.2
      _ ≤ (factor : ℝ≥0∞) ^ 3 * ((factor : ℝ≥0∞) *
          ∫⁻ z in s, ENNReal.ofReal (chart.volumeDensity data z)) :=
        by gcongr
      _ = _ := by ring
  · calc
      (∫⁻ z in s, ENNReal.ofReal (chart.volumeDensity data z))
          ≤ (factor : ℝ≥0∞) * ∫⁻ z in s, ENNReal.ofReal (j z) := hlowIntegral
      _ ≤ (factor : ℝ≥0∞) * ((factor : ℝ≥0∞) ^ 3 *
          data.volume (chart.chart.symm '' s)) := by gcongr; exact hlinear.1
      _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
/-- Intrinsic volume has the metric determinant density in local interior coordinates. -/
theorem volume_image_inverse (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    {s : Set SpatialPoint} (hs : MeasurableSet s) (htarget : s ⊆ chart.chart.target) :
    data.volume (chart.chart.symm '' s) =
      ∫⁻ z in s, ENNReal.ofReal (chart.volumeDensity data z) := by
  have h := GeometricMeasure.measure_eq_of_locally_arbitrarily_close
    (chart.coordinateVolume data)
    ((volume : Measure SpatialPoint).withDensity (fun z => ENNReal.ofReal (chart.volumeDensity data z)))
    hs (HereditarilyLindelofSpace.isLindelof s) 4 (by
      intro factor hfactor center hc
      obtain ⟨u, hu, -, hcomparison⟩ :=
        chart.coordinateVolume_local_comparison data hinterior (htarget hc) hfactor
      exact ⟨u, hu, hcomparison⟩)
  rwa [chart.coordinateVolume_apply data hs htarget, withDensity_apply _ hs] at h

set_option backward.isDefEq.respectTransparency false in
/-- The full coordinate pushforward measure is Lebesgue measure with metric density,
restricted to the chart target. -/
theorem coordinateVolume_eq (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point) :
    chart.coordinateVolume data =
      ((volume : Measure SpatialPoint).withDensity
        (fun z => ENNReal.ofReal (chart.volumeDensity data z))).restrict chart.chart.target := by
  ext s hs
  have hst : MeasurableSet (s ∩ chart.chart.target) :=
    hs.inter chart.chart.open_target.measurableSet
  have hset : chart.chart ⁻¹' s ∩ chart.chart.source =
      chart.chart.symm '' (s ∩ chart.chart.target) := by
    ext y
    constructor
    · rintro ⟨hy, hsource⟩
      exact ⟨chart.chart y, ⟨hy, chart.chart.map_source hsource⟩,
        chart.chart.left_inv hsource⟩
    · rintro ⟨z, ⟨hz, htarget⟩, rfl⟩
      exact ⟨by simpa only [mem_preimage, chart.chart.right_inv htarget] using hz,
        chart.chart.map_target htarget⟩
  rw [coordinateVolume, Measure.map_apply_of_aemeasurable
    (chart.chart.continuousOn.aemeasurable chart.chart.open_source.measurableSet) hs,
    Measure.restrict_apply' chart.chart.open_source.measurableSet, hset,
    chart.volume_image_inverse data hinterior hst inter_subset_right,
    Measure.restrict_apply hs, withDensity_apply _ hst]

end MeasureFormula

end

end JSPPenrose.SmoothCoordinateChart
