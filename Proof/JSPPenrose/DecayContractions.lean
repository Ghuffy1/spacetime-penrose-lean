module

public import JSPPenrose.DecayIntegrability
public import JSPPenrose.IntegrableConstraints
public import JSPPenrose.CoordinateScalarCurvature

/-!
Integrable quadratic contractions of the second fundamental form on the
asymptotic end, and integrability of scalar curvature from the actual constraint.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

theorem norm_tensorTrace_le (metric tensor : TensorField) (x : SpatialPoint) :
    ‖tensorTrace metric tensor x‖ ≤ 9 * ‖(metric x)⁻¹‖ * ‖tensor x‖ := by
  have h : ‖tensorTrace metric tensor x‖ ≤
      ∑ _a : SpatialIndex, ∑ _b : SpatialIndex, ‖(metric x)⁻¹‖ * ‖tensor x‖ := by
    unfold tensorTrace
    apply norm_sum_le_of_le
    intro a _
    apply norm_sum_le_of_le
    intro b _
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_apply_le_norm _) (Matrix.norm_apply_le_norm _)
      (norm_nonneg _) (norm_nonneg _)
  calc
    ‖tensorTrace metric tensor x‖ ≤ _ := h
    _ = _ := by simp [Finset.sum_const]; ring

theorem norm_tensorTrace_sq_le (metric tensor : TensorField) (x : SpatialPoint) :
    ‖(tensorTrace metric tensor x) ^ 2‖ ≤
      81 * ‖(metric x)⁻¹‖ ^ 2 * ‖tensor x‖ ^ 2 := by
  rw [norm_pow]
  calc
    ‖tensorTrace metric tensor x‖ ^ 2 ≤ (9 * ‖(metric x)⁻¹‖ * ‖tensor x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_tensorTrace_le metric tensor x) 2
    _ = _ := by ring

theorem norm_tensorNormSq_le (metric tensor : TensorField) (x : SpatialPoint) :
    ‖tensorNormSq metric tensor x‖ ≤
      81 * ‖(metric x)⁻¹‖ ^ 2 * ‖tensor x‖ ^ 2 := by
  have h : ‖tensorNormSq metric tensor x‖ ≤
      ∑ _a : SpatialIndex, ∑ _b : SpatialIndex, ∑ _c : SpatialIndex,
        ∑ _d : SpatialIndex, ‖(metric x)⁻¹‖ * ‖(metric x)⁻¹‖ * ‖tensor x‖ * ‖tensor x‖ := by
    unfold tensorNormSq
    apply norm_sum_le_of_le
    intro a _
    apply norm_sum_le_of_le
    intro b _
    apply norm_sum_le_of_le
    intro c _
    apply norm_sum_le_of_le
    intro d _
    simp only [norm_mul]
    gcongr <;> exact Matrix.norm_apply_le_norm _
  calc
    ‖tensorNormSq metric tensor x‖ ≤ _ := h
    _ = _ := by simp [Finset.sum_const]; ring

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_radius_inverseMetric_bound (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ radius > (0 : ℝ), ∀ x : SpatialPoint, radius < ‖x‖ →
      ‖(endChart.metricInCoordinates data x)⁻¹‖ ≤ 2 := by
  have heventually : ∀ᶠ x in cocompact SpatialPoint,
      ‖(endChart.metricInCoordinates data x)⁻¹‖ < 2 :=
    (endChart.inverseMetric_tendsto_one data hdecay).norm.eventually_lt_const (by norm_num)
  obtain ⟨K, hK, hproperty⟩ := mem_cocompact.mp heventually
  obtain ⟨radius, hradius, hbound⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨radius, hradius, ?_⟩
  intro x hx
  exact (hproperty (fun h => (not_le_of_gt hx) (hbound x h))).le

variable [T2Space M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem integrable_comp_inverseChart (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {f : M → ℝ} (hf : Continuous f)
    (hint : Integrable f data.volume) :
    Integrable (f ∘ endChart.chart.symm) (endChart.coordinateVolume data) := by
  have htarget : ∀ᵐ x ∂endChart.coordinateVolume data, x ∈ endChart.chart.target := by
    rw [endChart.coordinateVolume_eq data]
    exact ae_restrict_mem endChart.chart.open_target.measurableSet
  have hcont : ContinuousOn (f ∘ endChart.chart.symm) endChart.chart.target :=
    hf.comp_continuousOn endChart.chart.symm.continuousOn
  have hindicator : AEStronglyMeasurable
      (endChart.chart.target.indicator (f ∘ endChart.chart.symm))
      (endChart.coordinateVolume data) :=
    (aestronglyMeasurable_indicator_iff endChart.chart.open_target.measurableSet).mpr
      (hcont.aestronglyMeasurable endChart.chart.open_target.measurableSet)
  have hmeas : AEStronglyMeasurable (f ∘ endChart.chart.symm)
      (endChart.coordinateVolume data) := by
    apply hindicator.congr
    filter_upwards [htarget] with x hx
    exact indicator_of_mem hx _
  apply (integrable_map_measure hmeas
    (endChart.chart.continuousOn.aemeasurable endChart.chart.open_source.measurableSet)).mpr
  apply hint.integrableOn.congr
  apply ae_restrict_of_forall_mem endChart.chart.open_source.measurableSet
  intro x hx
  simp only [Function.comp_def, endChart.chart.left_inv hx]

omit [T2Space M] in
theorem exists_radius_quadraticContractions_integrable (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      IntegrableOn (fun x => (tensorTrace (endChart.metricInCoordinates data)
        (endChart.tensorInCoordinates data) x) ^ 2)
        {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) ∧
      IntegrableOn (tensorNormSq (endChart.metricInCoordinates data)
        (endChart.tensorInCoordinates data))
        {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) := by
  obtain ⟨r₁, hr₁, hint⟩ := endChart.exists_radius_tensor_norm_sq_integrable data hdecay
  obtain ⟨r₂, _, hinv⟩ := endChart.exists_radius_inverseMetric_bound data hdecay
  let radius := max r₁ (max r₂ endChart.radius)
  have hr₁R : r₁ ≤ radius := le_max_left _ _
  have hr₂R : r₂ ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hrend : endChart.radius ≤ radius := (le_max_right _ _).trans (le_max_right _ _)
  have htarget : {x : SpatialPoint | radius < ‖x‖} ⊆ endChart.chart.target := by
    intro x hx
    rw [endChart.chart_target]
    exact hrend.trans_lt hx
  have hs : MeasurableSet {x : SpatialPoint | radius < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hmajorant : IntegrableOn (fun x => 324 * ‖endChart.tensorInCoordinates data x‖ ^ 2)
      {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) :=
    (hint.mono_set (fun x hx => hr₁R.trans_lt hx)).const_mul 324
  have htrace : Continuous (data.intrinsicTrace data.secondFundamentalForm) :=
    (show ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ _ from fun x =>
      data.intrinsicTrace_smoothAt (data.tensor_smooth.contMDiffAt (x := x))).continuous
  have hnorm : Continuous (data.intrinsicTensorNormSq data.secondFundamentalForm) :=
    (show ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ _ from fun x =>
      data.intrinsicTensorNormSq_smoothAt (data.tensor_smooth.contMDiffAt (x := x))).continuous
  have htraceCoord : ContinuousOn (tensorTrace (endChart.metricInCoordinates data)
      (endChart.tensorInCoordinates data)) {x : SpatialPoint | radius < ‖x‖} := by
    apply ((htrace.comp_continuousOn endChart.chart.symm.continuousOn).mono htarget).congr
    intro x hx
    exact (endChart.intrinsicTrace_eq_coordinates data data.secondFundamentalForm (htarget hx)).symm
  have hnormCoord : ContinuousOn (tensorNormSq (endChart.metricInCoordinates data)
      (endChart.tensorInCoordinates data)) {x : SpatialPoint | radius < ‖x‖} := by
    apply ((hnorm.comp_continuousOn endChart.chart.symm.continuousOn).mono htarget).congr
    intro x hx
    exact (endChart.intrinsicTensorNormSq_eq_coordinates data data.secondFundamentalForm
      (htarget hx)).symm
  have hbound (x : SpatialPoint) (hx : radius < ‖x‖) :
      81 * ‖(endChart.metricInCoordinates data x)⁻¹‖ ^ 2 *
        ‖endChart.tensorInCoordinates data x‖ ^ 2 ≤
      324 * ‖endChart.tensorInCoordinates data x‖ ^ 2 := by
    have hi := pow_le_pow_left₀ (norm_nonneg _) (hinv x (hr₂R.trans_lt hx)) 2
    nlinarith [sq_nonneg ‖endChart.tensorInCoordinates data x‖]
  refine ⟨radius, hr₁.trans_le hr₁R, hrend, ?_, ?_⟩
  · apply hmajorant.mono' ((htraceCoord.pow 2).aestronglyMeasurable hs)
    apply ae_restrict_of_forall_mem hs
    intro x hx
    exact (norm_tensorTrace_sq_le _ _ x).trans (hbound x hx)
  · apply hmajorant.mono' (hnormCoord.aestronglyMeasurable hs)
    apply ae_restrict_of_forall_mem hs
    intro x hx
    exact (norm_tensorNormSq_le _ _ x).trans (hbound x hx)

theorem exists_radius_energy_and_scalarCurvature_integrable (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (hconstraints : data.HasIntegrableConstraints) :
    ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      IntegrableOn (energyDensity (endChart.metricInCoordinates data)
        (endChart.tensorInCoordinates data))
        {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) ∧
      IntegrableOn (coordinateScalarCurvature (endChart.metricInCoordinates data))
        {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) := by
  obtain ⟨r₁, hr₁, hrend, htrace, hnorm⟩ :=
    endChart.exists_radius_quadraticContractions_integrable data hdecay
  obtain ⟨r₂, _, hiff⟩ := endChart.exists_radius_integrableOn_iff data hdecay (F := ℝ)
  let radius := max r₁ r₂
  have hr₁R : r₁ ≤ radius := le_max_left _ _
  have hr₂R : r₂ ≤ radius := le_max_right _ _
  have htarget : {x : SpatialPoint | radius < ‖x‖} ⊆ endChart.chart.target := by
    intro x hx
    rw [endChart.chart_target]
    exact (hrend.trans hr₁R).trans_lt hx
  have hcompose := endChart.integrable_comp_inverseChart data
    data.intrinsicEnergyDensity_smooth.continuous hconstraints.1
  have hpullback : IntegrableOn (data.intrinsicEnergyDensity ∘ endChart.chart.symm)
      {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) :=
    ((hiff _).mp hcompose.integrableOn).mono_set (fun x hx => hr₂R.trans_lt hx)
  have henergy : IntegrableOn (energyDensity (endChart.metricInCoordinates data)
      (endChart.tensorInCoordinates data))
      {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) := by
    apply hpullback.congr
    apply ae_restrict_of_forall_mem (isOpen_lt continuous_const continuous_norm).measurableSet
    intro x hx
    exact endChart.intrinsicEnergyDensity_eq_coordinates data (htarget hx)
  have htraceR : IntegrableOn (fun x => (tensorTrace (endChart.metricInCoordinates data)
      (endChart.tensorInCoordinates data) x) ^ 2)
      {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) :=
    htrace.mono_set (fun x hx => hr₁R.trans_lt hx)
  have hnormR : IntegrableOn (tensorNormSq (endChart.metricInCoordinates data)
      (endChart.tensorInCoordinates data))
      {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) :=
    hnorm.mono_set (fun x hx => hr₁R.trans_lt hx)
  refine ⟨radius, hr₁.trans_le hr₁R, hrend.trans hr₁R, henergy, ?_⟩
  apply (((henergy.const_mul 2).sub htraceR).add hnormR).congr
  apply Filter.Eventually.of_forall
  intro x
  dsimp
  unfold energyDensity
  ring

end AsymptoticEnd

end

end JSPPenrose
