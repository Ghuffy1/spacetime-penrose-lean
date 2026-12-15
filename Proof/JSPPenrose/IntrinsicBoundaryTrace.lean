module

public import JSPPenrose.AmbientVectorGreen
public import JSPPenrose.IntrinsicScalarSource
public import JSPPenrose.ScalarProductRules

/-! A physical-boundary L2 trace estimate on the original mixed energy generators. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance boundaryTraceMeasurableSpace : MeasurableSpace M := borel M
local instance boundaryTraceBorelSpace : BorelSpace M := ⟨rfl⟩

private theorem boundary_pairing_normal (data : SmoothInitialData M)
    (normal : SpatialVectorField M)
    (hagrees : ∀ point : BoundaryPoint M, normal point.val = data.boundaryUnitNormal.value point)
    {point : M} (hpoint : point ∈ (𝓡∂ 3).boundary M) :
    data.boundaryNormalPairing normal point = 1 := by
  rw [SmoothInitialData.boundaryNormalPairing, dif_pos hpoint, hagrees ⟨point, hpoint⟩]
  exact (data.boundaryUnitNormal.isUnitNormal ⟨point, hpoint⟩).1

theorem surfaceAreaMeasure_boundary_finite (data : SmoothInitialData M) (endChart : AsymptoticEnd M) :
    IsFiniteMeasure (data.surfaceAreaMeasure.restrict ((𝓡∂ 3).boundary M)) := by
  obtain ⟨normal, hnormal, hsupport, hagrees⟩ := data.exists_compact_boundaryNormal_extension endChart
  have hgreen := data.integral_vectorGreenIntegrand_eq_boundary endChart normal (fun _ => 1)
    hnormal hsupport contMDiff_const
  have hone : Integrable (fun _ : M => (1 : ℝ))
      (data.surfaceAreaMeasure.restrict ((𝓡∂ 3).boundary M)) := by
    apply hgreen.2.1.congr
    filter_upwards [ae_restrict_mem ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).measurableSet]
      with point hpoint
    simp only [one_mul, boundary_pairing_normal data normal hagrees hpoint]
  exact (integrable_const_iff_isFiniteMeasure (by norm_num : (1 : ℝ) ≠ 0)).mp hone

private theorem square_green_bound (data : SmoothInitialData M) (normal : SpatialVectorField M)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (point : M) (divergenceBound normalBound : ℝ)
    (hdivergence : |data.vectorDivergence normal point| ≤ divergenceBound)
    (hnormalBound : data.tangentNorm point (normal point) ≤ normalBound)
    (hdivergenceNonneg : 0 ≤ divergenceBound) (hnormalNonneg : 0 ≤ normalBound) :
    |data.vectorGreenIntegrand normal (fun other => function other ^ 2) point| ≤
      (divergenceBound + normalBound + 1) * data.scalarH1Density function point := by
  let gradientNorm := data.tangentNorm point (data.gradient function point)
  have hgradient : 0 ≤ gradientNorm := data.tangentNorm_nonneg _ _
  have hderivative : |mvfderiv (I := 𝓡∂ 3) function point (normal point)| ≤
      gradientNorm * normalBound := by
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    rw [← data.gradient_pairing]
    have h := abs_real_inner_le_norm (data.gradient function point) (normal point)
    change |data.metric.inner point (data.gradient function point) (normal point)| ≤ _ at h
    rw [← data.tangentNorm_eq_bundle_norm point (data.gradient function point),
      ← data.tangentNorm_eq_bundle_norm point (normal point)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hnormalBound hgradient)
  have hfirst : |2 * function point * mvfderiv (I := 𝓡∂ 3) function point (normal point)| ≤
      2 * |function point| * (gradientNorm * normalBound) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hderivative (mul_nonneg (by norm_num) (abs_nonneg _))
  have hsecond : |function point ^ 2 * data.vectorDivergence normal point| ≤
      function point ^ 2 * divergenceBound := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hdivergence (sq_nonneg _)
  have hquadratic : 2 * |function point| * (gradientNorm * normalBound) ≤
      normalBound * (function point ^ 2 + gradientNorm ^ 2) := by
    have h := sq_nonneg (|function point| - gradientNorm)
    have hy : 2 * |function point| * gradientNorm ≤ function point ^ 2 + gradientNorm ^ 2 := by
      nlinarith only [h, sq_abs (function point)]
    nlinarith only [mul_le_mul_of_nonneg_right hy hnormalNonneg]
  have hsum := (abs_add_le (2 * function point * mvfderiv (I := 𝓡∂ 3) function point (normal point))
    (function point ^ 2 * data.vectorDivergence normal point)).trans (add_le_add hfirst hsecond)
  have hformula : data.vectorGreenIntegrand normal (fun other => function other ^ 2) point =
      2 * function point * mvfderiv (I := 𝓡∂ 3) function point (normal point) +
        function point ^ 2 * data.vectorDivergence normal point := by
    rw [SmoothInitialData.vectorGreenIntegrand, ← data.gradient_pairing,
      data.gradient_square function point (hfunction.mdifferentiableAt (by simp))]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, data.gradient_pairing]
  rw [hformula]
  dsimp only [SmoothInitialData.scalarH1Density]
  change _ ≤ (divergenceBound + normalBound + 1) * (function point ^ 2 + gradientNorm ^ 2)
  nlinarith only [hsum, hquadratic, mul_nonneg hdivergenceNonneg (sq_nonneg gradientNorm),
    sq_nonneg (function point), sq_nonneg gradientNorm]

theorem exists_boundary_trace_square_bound (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    {domain : Set M} (hcompact : IsCompact (closure domain)) :
    ∃ constant > (0 : ℝ), ∀ function : EnergyGenerator data domain hcompact,
      (∫ point in (𝓡∂ 3).boundary M,
        (EnergyGenerator.toSmooth data hcompact function : M → ℝ) point ^ 2 ∂data.surfaceAreaMeasure) ≤
          constant * ‖function‖ ^ 2 := by
  obtain ⟨normal, hnormal, hsupport, hagrees⟩ := data.exists_compact_boundaryNormal_extension endChart
  have hdivergence : Continuous (data.vectorDivergence normal) :=
    (show ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.vectorDivergence normal) from
      fun point => data.vectorDivergence_smoothAt (hnormal point)).continuous
  have hnorm : Continuous (fun point => data.tangentNorm point (normal point)) := by
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
      ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
    exact (show ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun point => data.metric.inner point (normal point) (normal point)) from
      fun point => (hnormal point).inner_bundle (hnormal point)).continuous.sqrt
  obtain ⟨divergenceBound, hdivergenceBound⟩ := hcompact.exists_bound_of_continuousOn hdivergence.continuousOn
  obtain ⟨normalBound, hnormalBound⟩ := hcompact.exists_bound_of_continuousOn hnorm.continuousOn
  let constant := max 0 divergenceBound + max 0 normalBound + 1
  have hconstant : 0 < constant := by
    dsimp only [constant]
    linarith only [le_max_left (0 : ℝ) divergenceBound, le_max_left (0 : ℝ) normalBound]
  refine ⟨constant, hconstant, ?_⟩
  intro function
  let scalar : M → ℝ := EnergyGenerator.toSmooth data hcompact function
  have hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar :=
    (EnergyGenerator.toSmooth data hcompact function).property.1
  have hgreen := data.integral_vectorGreenIntegrand_eq_boundary endChart normal
    (fun point => scalar point ^ 2) hnormal hsupport (hscalar.pow 2)
  have hidentity : (∫ point, data.vectorGreenIntegrand normal (fun point => scalar point ^ 2) point ∂data.volume) =
      -(∫ point in (𝓡∂ 3).boundary M, scalar point ^ 2 ∂data.surfaceAreaMeasure) := by
    rw [hgreen.2.2]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).measurableSet]
      with point hpoint
    simp only [boundary_pairing_normal data normal hagrees hpoint, mul_one]
  have hbound (point : M) : |data.vectorGreenIntegrand normal (fun point => scalar point ^ 2) point| ≤
      constant * data.scalarH1Density scalar point := by
    by_cases hpoint : point ∈ domain
    · apply square_green_bound data normal scalar hscalar point (max 0 divergenceBound) (max 0 normalBound)
      · apply le_trans _ (le_max_right _ _)
        simpa only [Real.norm_eq_abs] using hdivergenceBound point (subset_closure hpoint)
      · apply (le_abs_self _).trans
        apply le_trans _ (le_max_right _ _)
        simpa only [Real.norm_eq_abs] using hnormalBound point (subset_closure hpoint)
      · exact le_max_left _ _
      · exact le_max_left _ _
    · have hgerm := generator_zero_near_artificial_boundary (EnergyGenerator.toSmooth data hcompact function) hpoint
      have hzero : scalar point = 0 := hgerm.self_of_nhds
      have hderivative : mvfderiv (I := 𝓡∂ 3) scalar point = 0 := by
        rw [mvfderiv_eq_of_eventuallyEq hgerm, mvfderiv_zero]
      have hgradient : data.gradient scalar point = 0 := (data.gradient_eq_zero_iff scalar point).mpr hderivative
      rw [SmoothInitialData.vectorGreenIntegrand, ← data.gradient_pairing,
        data.gradient_square scalar point (hscalar.mdifferentiableAt (by simp)), hzero]
      simp only [zero_mul, mul_zero, zero_smul, map_zero, ContinuousLinearMap.zero_apply, add_zero, abs_zero,
        SmoothInitialData.scalarH1Density, hzero, hgradient, data.tangentNorm_zero, zero_pow two_ne_zero, le_refl]
  have henergy := data.scalarH1Density_integrable scalar hscalar
    (generator_compact_support hcompact (EnergyGenerator.toSmooth data hcompact function))
  calc
    _ = -(∫ point, data.vectorGreenIntegrand normal (fun point => scalar point ^ 2) point ∂data.volume) := by
      linarith only [hidentity]
    _ ≤ |∫ point, data.vectorGreenIntegrand normal (fun point => scalar point ^ 2) point ∂data.volume| :=
      neg_le_abs _
    _ ≤ ∫ point, |data.vectorGreenIntegrand normal (fun point => scalar point ^ 2) point| ∂data.volume :=
      abs_integral_le_integral_abs
    _ ≤ ∫ point, constant * data.scalarH1Density scalar point ∂data.volume :=
      integral_mono (by simpa only [Real.norm_eq_abs] using hgreen.1.norm)
        (henergy.const_mul constant) hbound
    _ = constant * ‖function‖ ^ 2 := by
      rw [integral_const_mul, EnergyGenerator.norm_sq, SmoothInitialData.scalarH1Energy]

end

end JSPPenrose.ManifoldMixedGraph
