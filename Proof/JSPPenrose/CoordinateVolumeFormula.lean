module

public import JSPPenrose.CoordinateVolumeDensity
public import JSPPenrose.NormalizedVolume
public import JSPPenrose.NormDetJacobian
public import JSPPenrose.LocalMeasureComparison

/-!
The nonlinear change-of-volume formula for the asymptotic coordinate chart.
The argument uses normalized local charts, the Euclidean Jacobian theorem,
and a countable disjoint refinement of the local comparison neighborhoods.
-/

@[expose] public section

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ENNReal NNReal Manifold ContDiff Topology

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The asymptotic chart lies in the manifold interior because its compact complement contains
the manifold boundary. -/
theorem source_subset_interior (endChart : AsymptoticEnd M) :
    endChart.chart.source ⊆ (𝓡∂ 3).interior M := by
  intro y hy
  apply ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint y).mpr
  intro hboundary
  have hcompact := endChart.boundary_subset hboundary
  rw [endChart.chart_source] at hy
  exact hy hcompact

/-- The asymptotic inverse chart read in the fixed metric tangent space at a chosen center. -/
def normalizedTransition (endChart : AsymptoticEnd M) (center : SpatialPoint)
    (z : SpatialPoint) : SpatialTangent (endChart.chart.symm center) :=
  RiemannianVolume.normalizedChart (I := 𝓡∂ 3) (endChart.chart.symm center)
    (endChart.chart.symm z)

set_option backward.isDefEq.respectTransparency false in
theorem normalizedTransition_smoothAt (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (center : SpatialPoint) {z : SpatialPoint}
    (hz : z ∈ endChart.chart.target)
    (hchart : endChart.chart.symm z ∈ (extChartAt (𝓡∂ 3) (endChart.chart.symm center)).source) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    ContDiffAt ℝ 1 (endChart.normalizedTransition center) z := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hchartSmooth := RiemannianVolume.normalizedChart_smoothAt
    (I := 𝓡∂ 3) (endChart.chart.symm center) hchart
  have hinverse : ContMDiffAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) 1 endChart.chart.symm z :=
    (endChart.inverse_smooth.contMDiffAt (endChart.chart.open_target.mem_nhds hz)).of_le (by simp)
  exact (hchartSmooth.comp z hinverse).contDiffAt

set_option backward.isDefEq.respectTransparency false in
theorem normalizedTransition_fderiv_self (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {center : SpatialPoint} (hc : center ∈ endChart.chart.target) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    fderiv ℝ (endChart.normalizedTransition center) center = endChart.inverseDifferential center := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hnormal := (RiemannianVolume.normalizedChart_smoothAt (I := 𝓡∂ 3)
    (endChart.chart.symm center) (mem_extChartAt_source (endChart.chart.symm center))).mdifferentiableAt
    one_ne_zero
  have hinverse := endChart.chart_differentiable.mdifferentiableAt_symm hc
  have h := mfderiv_comp center hnormal hinverse
  rw [RiemannianVolume.normalizedChart_mfderiv_self, ContinuousLinearMap.id_comp,
    mfderiv_eq_fderiv] at h
  convert! h using 1

set_option backward.isDefEq.respectTransparency false in
theorem normalizedTransition_normDet_self (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {center : SpatialPoint} (hc : center ∈ endChart.chart.target) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    (fderiv ℝ (endChart.normalizedTransition center) center).toLinearMap.normDet =
      endChart.volumeDensity data center := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  rw [endChart.normalizedTransition_fderiv_self data hc]
  exact endChart.inverseDifferential_normDet data center

set_option backward.isDefEq.respectTransparency false in
theorem normalizedTransition_volume (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (center : SpatialPoint) {s : Set SpatialPoint}
    (hs : MeasurableSet s) (htarget : s ⊆ endChart.chart.target)
    (hchart : endChart.chart.symm '' s ⊆
      (extChartAt (𝓡∂ 3) (endChart.chart.symm center)).source) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    letI : MeasurableSpace (SpatialTangent (endChart.chart.symm center)) := borel _
    letI : BorelSpace (SpatialTangent (endChart.chart.symm center)) := ⟨rfl⟩
    GeometricMeasure.ofDimension 3 (SpatialTangent (endChart.chart.symm center))
        (endChart.normalizedTransition center '' s) =
      ∫⁻ z in s, ENNReal.ofReal
        (fderiv ℝ (endChart.normalizedTransition center) z).toLinearMap.normDet := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : MeasurableSpace (SpatialTangent (endChart.chart.symm center)) := borel _
  let : BorelSpace (SpatialTangent (endChart.chart.symm center)) := ⟨rfl⟩
  have hsmooth z hz := endChart.normalizedTransition_smoothAt data center (htarget hz)
    (hchart ⟨z, hz, rfl⟩)
  have hinj : InjOn (endChart.normalizedTransition center) s := by
    intro a ha b hb hab
    apply endChart.chart.symm.injOn (htarget ha) (htarget hb)
    apply (extChartAt (𝓡∂ 3) (endChart.chart.symm center)).injOn
      (hchart ⟨a, ha, rfl⟩) (hchart ⟨b, hb, rfl⟩)
    exact (RiemannianVolume.chartLinearEquiv (I := 𝓡∂ 3)
      (endChart.chart.symm center)).symm.injective hab
  have h := GeometricMeasure.lintegral_normDet_eq_volume_image
    (show Module.finrank ℝ SpatialPoint =
      Module.finrank ℝ (SpatialTangent (endChart.chart.symm center)) from rfl) hs
    (fun z hz => (hsmooth z hz).differentiableAt one_ne_zero |>.hasFDerivAt.hasFDerivWithinAt) hinj
  simpa only [SpatialPoint, finrank_euclideanSpace_fin] using h.symm

section MeasureFormula

variable [T2Space M]

local instance coordinateFormulaMeasurableSpace : MeasurableSpace M := borel M
local instance coordinateFormulaBorelSpace : BorelSpace M := ⟨rfl⟩

/-- Intrinsic volume pushed into the specified asymptotic chart. -/
def coordinateVolume (endChart : AsymptoticEnd M) (data : SmoothInitialData M) :
    Measure SpatialPoint :=
  Measure.map endChart.chart (data.volume.restrict endChart.chart.source)

theorem coordinateVolume_apply (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    {s : Set SpatialPoint} (hs : MeasurableSet s) (htarget : s ⊆ endChart.chart.target) :
    endChart.coordinateVolume data s = data.volume (endChart.chart.symm '' s) := by
  rw [coordinateVolume, Measure.map_apply_of_aemeasurable
    (endChart.chart.continuousOn.aemeasurable endChart.chart.open_source.measurableSet) hs,
    Measure.restrict_apply' endChart.chart.open_source.measurableSet, inter_comm]
  congr 1
  exact (endChart.chart.toPartialEquiv.symm_image_eq_source_inter_preimage htarget).symm

set_option backward.isDefEq.respectTransparency false in
/-- Local comparison with the coordinate density has an error that tends to one. -/
theorem coordinateVolume_local_comparison (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {center : SpatialPoint} (hc : center ∈ endChart.chart.target)
    {factor : ℝ≥0} (hfactor : 1 < factor) :
    ∃ u ∈ 𝓝 center, u ⊆ endChart.chart.target ∧ ∀ s, MeasurableSet s → s ⊆ u →
      endChart.coordinateVolume data s ≤ (factor : ℝ≥0∞) ^ 4 *
        ((volume : Measure SpatialPoint).withDensity
          (fun z => ENNReal.ofReal (endChart.volumeDensity data z))) s ∧
      ((volume : Measure SpatialPoint).withDensity
          (fun z => ENNReal.ofReal (endChart.volumeDensity data z))) s ≤
        (factor : ℝ≥0∞) ^ 4 * endChart.coordinateVolume data s := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := data.metricEMetricSpace
  let : MeasurableSpace (SpatialTangent (endChart.chart.symm center)) := borel _
  let : BorelSpace (SpatialTangent (endChart.chart.symm center)) := ⟨rfl⟩
  let j : SpatialPoint → ℝ := fun z =>
    (fderiv ℝ (endChart.normalizedTransition center) z).toLinearMap.normDet
  have hj : ContinuousAt j center := GeometricMeasure.continuousAt_normDet_fderiv
    (endChart.normalizedTransition_smoothAt data center hc
      (mem_extChartAt_source (endChart.chart.symm center)))
  have hjvalue : j center = endChart.volumeDensity data center :=
    endChart.normalizedTransition_normDet_self data hc
  have hρ := (endChart.volumeDensity_contDiffAt data hc).continuousAt
  have hρpos := endChart.volumeDensity_pos data hc
  have hfactorReal : (1 : ℝ) < factor := by exact_mod_cast hfactor
  have hupper : ∀ᶠ z in 𝓝 center, j z < (factor : ℝ) * endChart.volumeDensity data z :=
    hj.eventually_lt (continuousAt_const.mul hρ) (by rw [hjvalue]; nlinarith)
  have hlower : ∀ᶠ z in 𝓝 center, endChart.volumeDensity data z < (factor : ℝ) * j z :=
    hρ.eventually_lt (continuousAt_const.mul hj) (by rw [hjvalue]; nlinarith)
  obtain ⟨v, hv, hsource, hcomparison⟩ := RiemannianVolume.normalizedChart_volume_comparison
    (I := 𝓡∂ 3) 3 (endChart.chart.symm center)
    (endChart.source_subset_interior (endChart.chart.map_target hc)) hfactor
  have hpreimage : endChart.chart.symm ⁻¹' v ∈ 𝓝 center :=
    (endChart.inverse_smooth.contMDiffAt (endChart.chart.open_target.mem_nhds hc)).continuousAt
      |>.preimage_mem_nhds hv
  let u := endChart.chart.target ∩ endChart.chart.symm ⁻¹' v ∩
    {z | j z < (factor : ℝ) * endChart.volumeDensity data z} ∩
    {z | endChart.volumeDensity data z < (factor : ℝ) * j z}
  have hu : u ∈ 𝓝 center :=
    inter_mem (inter_mem (inter_mem (endChart.chart.open_target.mem_nhds hc) hpreimage) hupper)
      hlower
  refine ⟨u, hu, fun z hz => hz.1.1.1, ?_⟩
  intro s hs hsu
  have hstarget : s ⊆ endChart.chart.target := fun z hz => (hsu hz).1.1.1
  have hsv : endChart.chart.symm '' s ⊆ v := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hsu hz).1.1.2
  have hlinear := hcomparison (endChart.chart.symm '' s) hsv
  have hchange := endChart.normalizedTransition_volume data center hs hstarget (hsv.trans hsource)
  have himage : RiemannianVolume.normalizedChart (I := 𝓡∂ 3)
      (endChart.chart.symm center) '' (endChart.chart.symm '' s) =
        endChart.normalizedTransition center '' s := by
    rw [image_image]
    rfl
  have hintrinsic : GeometricMeasure.ofDimension 3 M = data.volume := rfl
  rw [himage, hintrinsic, hchange] at hlinear
  change (∫⁻ z in s, ENNReal.ofReal (j z)) ≤
      (factor : ℝ≥0∞) ^ 3 * data.volume (endChart.chart.symm '' s) ∧
    data.volume (endChart.chart.symm '' s) ≤
      (factor : ℝ≥0∞) ^ 3 * ∫⁻ z in s, ENNReal.ofReal (j z) at hlinear
  have huppIntegral : (∫⁻ z in s, ENNReal.ofReal (j z)) ≤
      (factor : ℝ≥0∞) * ∫⁻ z in s, ENNReal.ofReal (endChart.volumeDensity data z) := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply setLIntegral_mono' hs
    intro z hz
    have h := ENNReal.ofReal_le_ofReal (hsu hz).1.2.le
    rw [ENNReal.ofReal_mul (p := (factor : ℝ)) (q := endChart.volumeDensity data z)
      (by positivity), ENNReal.ofReal_coe_nnreal] at h
    exact h
  have hlowIntegral : (∫⁻ z in s, ENNReal.ofReal (endChart.volumeDensity data z)) ≤
      (factor : ℝ≥0∞) * ∫⁻ z in s, ENNReal.ofReal (j z) := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply setLIntegral_mono' hs
    intro z hz
    have h := ENNReal.ofReal_le_ofReal (hsu hz).2.le
    rw [ENNReal.ofReal_mul (p := (factor : ℝ)) (q := j z) (by positivity),
      ENNReal.ofReal_coe_nnreal] at h
    exact h
  rw [endChart.coordinateVolume_apply data hs hstarget, withDensity_apply _ hs]
  constructor
  · calc
      data.volume (endChart.chart.symm '' s)
          ≤ (factor : ℝ≥0∞) ^ 3 * ∫⁻ z in s, ENNReal.ofReal (j z) := hlinear.2
      _ ≤ (factor : ℝ≥0∞) ^ 3 * ((factor : ℝ≥0∞) *
          ∫⁻ z in s, ENNReal.ofReal (endChart.volumeDensity data z)) :=
        by gcongr
      _ = _ := by ring
  · calc
      (∫⁻ z in s, ENNReal.ofReal (endChart.volumeDensity data z))
          ≤ (factor : ℝ≥0∞) * ∫⁻ z in s, ENNReal.ofReal (j z) := hlowIntegral
      _ ≤ (factor : ℝ≥0∞) * ((factor : ℝ≥0∞) ^ 3 *
          data.volume (endChart.chart.symm '' s)) := by gcongr; exact hlinear.1
      _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
/-- Intrinsic volume has the metric determinant density in the actual asymptotic coordinates. -/
theorem volume_image_inverse (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    {s : Set SpatialPoint} (hs : MeasurableSet s) (htarget : s ⊆ endChart.chart.target) :
    data.volume (endChart.chart.symm '' s) =
      ∫⁻ z in s, ENNReal.ofReal (endChart.volumeDensity data z) := by
  have h := GeometricMeasure.measure_eq_of_locally_arbitrarily_close
    (endChart.coordinateVolume data)
    ((volume : Measure SpatialPoint).withDensity (fun z => ENNReal.ofReal (endChart.volumeDensity data z)))
    hs (HereditarilyLindelofSpace.isLindelof s) 4 (by
      intro factor hfactor center hc
      obtain ⟨u, hu, -, hcomparison⟩ :=
        endChart.coordinateVolume_local_comparison data (htarget hc) hfactor
      exact ⟨u, hu, hcomparison⟩)
  rwa [endChart.coordinateVolume_apply data hs htarget, withDensity_apply _ hs] at h

set_option backward.isDefEq.respectTransparency false in
/-- The full coordinate pushforward measure is Lebesgue measure with metric density,
restricted to the chart target. -/
theorem coordinateVolume_eq (endChart : AsymptoticEnd M) (data : SmoothInitialData M) :
    endChart.coordinateVolume data =
      ((volume : Measure SpatialPoint).withDensity
        (fun z => ENNReal.ofReal (endChart.volumeDensity data z))).restrict endChart.chart.target := by
  ext s hs
  have hst : MeasurableSet (s ∩ endChart.chart.target) :=
    hs.inter endChart.chart.open_target.measurableSet
  have hset : endChart.chart ⁻¹' s ∩ endChart.chart.source =
      endChart.chart.symm '' (s ∩ endChart.chart.target) := by
    ext y
    constructor
    · rintro ⟨hy, hsource⟩
      exact ⟨endChart.chart y, ⟨hy, endChart.chart.map_source hsource⟩,
        endChart.chart.left_inv hsource⟩
    · rintro ⟨z, ⟨hz, htarget⟩, rfl⟩
      exact ⟨by simpa only [mem_preimage, endChart.chart.right_inv htarget] using hz,
        endChart.chart.map_target htarget⟩
  rw [coordinateVolume, Measure.map_apply_of_aemeasurable
    (endChart.chart.continuousOn.aemeasurable endChart.chart.open_source.measurableSet) hs,
    Measure.restrict_apply' endChart.chart.open_source.measurableSet, hset,
    endChart.volume_image_inverse data hst inter_subset_right,
    Measure.restrict_apply hs, withDensity_apply _ hst]

end MeasureFormula

end

end JSPPenrose.AsymptoticEnd
