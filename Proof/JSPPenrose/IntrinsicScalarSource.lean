module

public import JSPPenrose.IntrinsicScalarEnergy
public import JSPPenrose.RegularizedSourceL2Map
public import JSPPenrose.ScalarSourceL2Bound
public import Mathlib.Topology.MetricSpace.Completion

/-!
The actual intrinsic regularized source defines a Lipschitz L2 map on
the completion of the smooth mixed-boundary generators. Restriction to
the compact truncation supplies integrability of the fixed coefficients
and lift. The Lipschitz constant depends on the drift bound alone.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicSourceMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicSourceBorelSpace : BorelSpace M := ⟨rfl⟩

theorem compact_restriction_memLp (data : SmoothInitialData M)
    (compact : Set M) (hcompact : IsCompact compact)
    (function : M → ℝ) (hfunction : Continuous function) :
    MemLp (compact.indicator function) 2 data.volume := by
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  let : IsFiniteMeasure (data.volume.restrict compact) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcompact.measure_lt_top⟩
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hfunction.continuousOn
  have hmem : MemLp function 2 (data.volume.restrict compact) :=
    MemLp.of_bound hfunction.aestronglyMeasurable bound (by
      filter_upwards [ae_restrict_mem hcompact.measurableSet] with point hpoint
      exact hbound point hpoint)
  exact (memLp_indicator_iff_restrict hcompact.measurableSet.nullMeasurableSet).mpr hmem

def compactRestrictionLp (data : SmoothInitialData M)
    (compact : Set M) (hcompact : IsCompact compact)
    (function : M → ℝ) (hfunction : Continuous function) : Lp ℝ 2 data.volume :=
  (compact_restriction_memLp data compact hcompact function hfunction).toLp
    (compact.indicator function)

theorem compactRestrictionLp_ae (data : SmoothInitialData M)
    (compact : Set M) (hcompact : IsCompact compact)
    (function : M → ℝ) (hfunction : Continuous function) :
    (compactRestrictionLp data compact hcompact function hfunction : M → ℝ)
      =ᵐ[data.volume] compact.indicator function :=
  (compact_restriction_memLp data compact hcompact function hfunction).coeFn_toLp

namespace EnergyGenerator

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))

def gradientSize (function : EnergyGenerator data domain hcompact) : M → ℝ :=
  fun point => data.tangentNorm point
    (data.gradient (toSmooth data hcompact function) point)

theorem gradientSize_continuous (function : EnergyGenerator data domain hcompact) :
    Continuous (gradientSize data hcompact function) :=
  data.gradientNorm_continuous (toSmooth data hcompact function)
    (toSmooth data hcompact function).property.1

theorem gradientSize_memLp (function : EnergyGenerator data domain hcompact) :
    MemLp (gradientSize data hcompact function) 2 data.volume := by
  exact (memLp_two_iff_integrable_sq
    (gradientSize_continuous data hcompact function).aestronglyMeasurable).mpr
      (data.gradient_square_integrable (toSmooth data hcompact function)
        (toSmooth data hcompact function).property.1
        (generator_compact_support hcompact (toSmooth data hcompact function)))

def gradientSizeLp (function : EnergyGenerator data domain hcompact) : Lp ℝ 2 data.volume :=
  (gradientSize_memLp data hcompact function).toLp (gradientSize data hcompact function)

theorem gradientSizeLp_ae (function : EnergyGenerator data domain hcompact) :
    (gradientSizeLp data hcompact function : M → ℝ) =ᵐ[data.volume]
      gradientSize data hcompact function :=
  (gradientSize_memLp data hcompact function).coeFn_toLp

theorem gradientSizeLp_norm_sq (function : EnergyGenerator data domain hcompact) :
    ‖gradientSizeLp data hcompact function‖ ^ 2 =
      ∫ point, gradientSize data hcompact function point ^ 2 ∂data.volume :=
  lp_norm_sq_eq_integral_sq (gradientSize_memLp data hcompact function)

theorem gradientSizeLp_norm_le (function : EnergyGenerator data domain hcompact) :
    ‖gradientSizeLp data hcompact function‖ ≤ ‖function‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [gradientSizeLp_norm_sq, norm_sq, SmoothInitialData.scalarH1Energy]
  apply integral_mono (gradientSize_memLp data hcompact function).integrable_sq
    (data.scalarH1Density_integrable (toSmooth data hcompact function)
      (toSmooth data hcompact function).property.1
      (generator_compact_support hcompact (toSmooth data hcompact function)))
  intro point
  exact le_add_of_nonneg_left (sq_nonneg _)

def regularizedSourceFunction (drift regularizer forcing lift : M → ℝ)
    (function : EnergyGenerator data domain hcompact) : M → ℝ :=
  data.regularizedLaplacianSource
    (fun point => (toSmooth data hcompact function : M → ℝ) point + lift point)
    drift regularizer forcing

theorem regularizedSourceFunction_continuous (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (function : EnergyGenerator data domain hcompact) :
    Continuous (regularizedSourceFunction data hcompact drift regularizer forcing lift function) :=
  data.regularizedLaplacianSource_continuous _ drift regularizer forcing
    ((toSmooth data hcompact function).property.1.add hlift) hdrift hregularizer hforcing

def regularizedSource (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (function : EnergyGenerator data domain hcompact) : Lp ℝ 2 data.volume :=
  compactRestrictionLp data (closure domain) hcompact
    (regularizedSourceFunction data hcompact drift regularizer forcing lift function)
    (regularizedSourceFunction_continuous data hcompact drift regularizer forcing lift
      hdrift hregularizer hforcing hlift function)

theorem regularizedSource_ae (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (function : EnergyGenerator data domain hcompact) :
    (regularizedSource data hcompact drift regularizer forcing lift hdrift hregularizer
      hforcing hlift function : M → ℝ) =ᵐ[data.volume]
      (closure domain).indicator
        (regularizedSourceFunction data hcompact drift regularizer forcing lift function) :=
  compactRestrictionLp_ae data (closure domain) hcompact _ _

theorem regularizedSourceFunction_abs_sub_le (drift regularizer forcing lift : M → ℝ)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (first second : EnergyGenerator data domain hcompact) (point : M) :
    |regularizedSourceFunction data hcompact drift regularizer forcing lift first point -
      regularizedSourceFunction data hcompact drift regularizer forcing lift second point| ≤
      |drift point| * gradientSize data hcompact (first - second) point := by
  have hfirst : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun other => (toSmooth data hcompact first : M → ℝ) other + lift other) point :=
    ((toSmooth data hcompact first).property.1.add hlift).mdifferentiableAt (by simp)
  have hsecond : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun other => (toSmooth data hcompact second : M → ℝ) other + lift other) point :=
    ((toSmooth data hcompact second).property.1.add hlift).mdifferentiableAt (by simp)
  have h := data.regularizedLaplacianSource_abs_sub_le_gradient_sub_at
    (fun other => (toSmooth data hcompact first : M → ℝ) other + lift other)
    (fun other => (toSmooth data hcompact second : M → ℝ) other + lift other)
    drift regularizer forcing point hfirst hsecond
  have hdifference :
      (fun other => ((toSmooth data hcompact first : M → ℝ) other + lift other) -
        ((toSmooth data hcompact second : M → ℝ) other + lift other)) =
      (toSmooth data hcompact (first - second) : M → ℝ) := by
    funext other
    change ((toSmooth data hcompact first : M → ℝ) other + lift other) -
      ((toSmooth data hcompact second : M → ℝ) other + lift other) =
      (toSmooth data hcompact first : M → ℝ) other - (toSmooth data hcompact second : M → ℝ) other
    ring
  rw [hdifference] at h
  exact h

theorem regularizedSource_norm_sub_le_of_drift_bound (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hdriftBound : ∀ point ∈ closure domain, |drift point| ≤ bound)
    (first second : EnergyGenerator data domain hcompact) :
    ‖regularizedSource data hcompact drift regularizer forcing lift hdrift hregularizer hforcing hlift first -
      regularizedSource data hcompact drift regularizer forcing lift hdrift hregularizer hforcing hlift second‖ ≤
        bound * ‖first - second‖ := by
  have hLp :
      ‖regularizedSource data hcompact drift regularizer forcing lift hdrift hregularizer hforcing hlift first -
        regularizedSource data hcompact drift regularizer forcing lift hdrift hregularizer hforcing hlift second‖ ≤
        bound * ‖gradientSizeLp data hcompact (first - second)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [regularizedSource_ae data hcompact drift regularizer forcing lift
        hdrift hregularizer hforcing hlift first,
      regularizedSource_ae data hcompact drift regularizer forcing lift
        hdrift hregularizer hforcing hlift second,
      Lp.coeFn_sub
        (regularizedSource data hcompact drift regularizer forcing lift hdrift hregularizer hforcing hlift first)
        (regularizedSource data hcompact drift regularizer forcing lift hdrift hregularizer hforcing hlift second),
      gradientSizeLp_ae data hcompact (first - second)]
        with point hfirst hsecond hdifference hgradient
    simp only [Pi.sub_apply] at hdifference
    rw [hdifference, hfirst, hsecond, hgradient, Real.norm_eq_abs]
    by_cases hpoint : point ∈ closure domain
    · rw [indicator_of_mem hpoint, indicator_of_mem hpoint]
      have hnonnegative : 0 ≤ gradientSize data hcompact (first - second) point :=
        data.tangentNorm_nonneg _ _
      rw [Real.norm_eq_abs, abs_of_nonneg hnonnegative]
      exact (regularizedSourceFunction_abs_sub_le data hcompact drift regularizer forcing lift
        hlift first second point).trans (by
          exact mul_le_mul_of_nonneg_right (hdriftBound point hpoint)
            (data.tangentNorm_nonneg _ _))
    · rw [indicator_of_notMem hpoint, indicator_of_notMem hpoint, sub_self, abs_zero]
      exact mul_nonneg hbound (norm_nonneg _)
  exact hLp.trans (mul_le_mul_of_nonneg_left
    (gradientSizeLp_norm_le data hcompact (first - second)) hbound)

theorem regularizedSource_lipschitzWith (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift) :
    ∃ bound : ℝ≥0, LipschitzWith bound
      (regularizedSource data hcompact drift regularizer forcing lift hdrift hregularizer hforcing hlift) := by
  obtain ⟨rawBound, hrawBound⟩ := hcompact.exists_bound_of_continuousOn hdrift.continuousOn
  let bound := max 0 rawBound
  have hbound : 0 ≤ bound := le_max_left _ _
  refine ⟨⟨bound, hbound⟩, LipschitzWith.of_dist_le_mul (fun first second => ?_)⟩
  simp only [dist_eq_norm]
  exact regularizedSource_norm_sub_le_of_drift_bound data hcompact drift regularizer forcing lift
    hdrift hregularizer hforcing hlift bound hbound
    (fun point hpoint => (hrawBound point hpoint).trans (le_max_right _ _)) first second

theorem homogeneous_source_function (drift : M → ℝ)
    (function : EnergyGenerator data domain hcompact) :
    regularizedSourceFunction data hcompact drift (fun _ => 0) (fun _ => 0) (fun _ => 0) function =
      fun point => drift point * gradientSize data hcompact function point := by
  funext point
  simp only [regularizedSourceFunction, SmoothInitialData.regularizedLaplacianSource,
    SmoothInitialData.regularizedGradientNorm, add_zero, zero_pow two_ne_zero,
    Real.sqrt_sq (data.tangentNorm_nonneg _ _), gradientSize]

end EnergyGenerator

namespace IntrinsicH1

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))

def regularizedSource (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift) :
    IntrinsicH1 data domain hcompact → Lp ℝ 2 data.volume :=
  UniformSpace.Completion.extension (EnergyGenerator.regularizedSource data hcompact
    drift regularizer forcing lift hdrift hregularizer hforcing hlift)

theorem regularizedSource_coe (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (function : EnergyGenerator data domain hcompact) :
    regularizedSource data hcompact drift regularizer forcing lift hdrift hregularizer hforcing hlift function =
      EnergyGenerator.regularizedSource data hcompact drift regularizer forcing lift
        hdrift hregularizer hforcing hlift function := by
  obtain ⟨bound, hbound⟩ := EnergyGenerator.regularizedSource_lipschitzWith data hcompact
    drift regularizer forcing lift hdrift hregularizer hforcing hlift
  exact UniformSpace.Completion.extension_coe hbound.uniformContinuous function

theorem regularizedSource_lipschitzWith (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift) :
    ∃ bound : ℝ≥0, LipschitzWith bound
      (regularizedSource data hcompact drift regularizer forcing lift hdrift hregularizer hforcing hlift) := by
  obtain ⟨bound, hbound⟩ := EnergyGenerator.regularizedSource_lipschitzWith data hcompact
    drift regularizer forcing lift hdrift hregularizer hforcing hlift
  exact ⟨bound, hbound.completion_extension⟩

theorem regularizedSource_continuous (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift) :
    Continuous (regularizedSource data hcompact drift regularizer forcing lift
      hdrift hregularizer hforcing hlift) :=
  (regularizedSource_lipschitzWith data hcompact drift regularizer forcing lift
    hdrift hregularizer hforcing hlift).choose_spec.continuous

theorem regularizedSource_coe_ae (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (function : EnergyGenerator data domain hcompact) :
    (regularizedSource data hcompact drift regularizer forcing lift hdrift hregularizer hforcing hlift
      function : M → ℝ) =ᵐ[data.volume]
        (closure domain).indicator (EnergyGenerator.regularizedSourceFunction data hcompact
          drift regularizer forcing lift function) := by
  rw [regularizedSource_coe]
  exact EnergyGenerator.regularizedSource_ae data hcompact drift regularizer forcing lift
    hdrift hregularizer hforcing hlift function

def homogeneousSource (drift : M → ℝ) (hdrift : Continuous drift) :
    IntrinsicH1 data domain hcompact → Lp ℝ 2 data.volume :=
  regularizedSource data hcompact drift (fun _ => 0) (fun _ => 0) (fun _ => 0)
    hdrift continuous_const continuous_const contMDiff_const

theorem homogeneousSource_coe (drift : M → ℝ) (hdrift : Continuous drift)
    (function : EnergyGenerator data domain hcompact) :
    homogeneousSource data hcompact drift hdrift function =
      EnergyGenerator.regularizedSource data hcompact drift (fun _ => 0) (fun _ => 0) (fun _ => 0)
        hdrift continuous_const continuous_const contMDiff_const function :=
  regularizedSource_coe data hcompact drift (fun _ => 0) (fun _ => 0) (fun _ => 0)
    hdrift continuous_const continuous_const contMDiff_const function

theorem homogeneousSource_coe_ae (drift : M → ℝ) (hdrift : Continuous drift)
    (function : EnergyGenerator data domain hcompact) :
    (homogeneousSource data hcompact drift hdrift function : M → ℝ) =ᵐ[data.volume]
      (closure domain).indicator
        (fun point => drift point * EnergyGenerator.gradientSize data hcompact function point) := by
  have h := regularizedSource_coe_ae data hcompact drift
    (fun _ => 0) (fun _ => 0) (fun _ => 0) hdrift continuous_const continuous_const
    contMDiff_const function
  rwa [EnergyGenerator.homogeneous_source_function] at h

theorem homogeneousSource_lipschitzWith (drift : M → ℝ) (hdrift : Continuous drift) :
    ∃ bound : ℝ≥0, LipschitzWith bound (homogeneousSource data hcompact drift hdrift) :=
  regularizedSource_lipschitzWith data hcompact drift (fun _ => 0) (fun _ => 0) (fun _ => 0)
    hdrift continuous_const continuous_const contMDiff_const

theorem homogeneousSource_continuous (drift : M → ℝ) (hdrift : Continuous drift) :
    Continuous (homogeneousSource data hcompact drift hdrift) :=
  (homogeneousSource_lipschitzWith data hcompact drift hdrift).choose_spec.continuous

theorem homogeneousSource_zero (drift : M → ℝ) (hdrift : Continuous drift) :
    homogeneousSource data hcompact drift hdrift 0 = 0 := by
  change homogeneousSource data hcompact drift hdrift
    ((0 : EnergyGenerator data domain hcompact) : IntrinsicH1 data domain hcompact) = 0
  apply Lp.ext
  filter_upwards [homogeneousSource_coe_ae data hcompact drift hdrift 0,
    Lp.coeFn_zero ℝ (2 : ℝ≥0∞) data.volume] with point hsource hzero
  rw [hsource, hzero]
  change (closure domain).indicator
    (fun other => drift other * EnergyGenerator.gradientSize data hcompact 0 other) point = 0
  by_cases hpoint : point ∈ closure domain
  · rw [indicator_of_mem hpoint]
    have hgradient : EnergyGenerator.gradientSize data hcompact 0 point = 0 := by
      let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      change data.tangentNorm point (data.gradient (0 : M → ℝ) point) = 0
      simp only [SmoothInitialData.gradient, mvfderiv_zero, map_zero, data.tangentNorm_zero]
    rw [hgradient, mul_zero]
  · rw [indicator_of_notMem hpoint]

theorem homogeneousSource_nonnegative_smul (drift : M → ℝ) (hdrift : Continuous drift)
    (scalar : ℝ) (hscalar : 0 ≤ scalar) (function : IntrinsicH1 data domain hcompact) :
    homogeneousSource data hcompact drift hdrift (scalar • function) =
      scalar • homogeneousSource data hcompact drift hdrift function := by
  have hscaledInput : Continuous (fun value : IntrinsicH1 data domain hcompact => scalar • value) :=
    (continuous_const_smul scalar : Continuous (fun value : IntrinsicH1 data domain hcompact => scalar • value))
  have hscaledOutput : Continuous (fun value : IntrinsicH1 data domain hcompact =>
      scalar • homogeneousSource data hcompact drift hdrift value) :=
    (continuous_const_smul scalar : Continuous (fun value : Lp ℝ 2 data.volume => scalar • value)).comp
      (homogeneousSource_continuous data hcompact drift hdrift)
  refine UniformSpace.Completion.induction_on function
    (isClosed_eq ((homogeneousSource_continuous data hcompact drift hdrift).comp hscaledInput)
      hscaledOutput) ?_
  intro generator
  rw [← UniformSpace.Completion.coe_smul]
  apply Lp.ext
  filter_upwards [homogeneousSource_coe_ae data hcompact drift hdrift (scalar • generator),
    homogeneousSource_coe_ae data hcompact drift hdrift generator,
    Lp.coeFn_smul scalar (homogeneousSource data hcompact drift hdrift generator)]
      with point hscaled hsource hsmul
  rw [hscaled, hsmul, Pi.smul_apply, hsource]
  by_cases hpoint : point ∈ closure domain
  · rw [indicator_of_mem hpoint, indicator_of_mem hpoint]
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    have hgradient : data.gradient (EnergyGenerator.toSmooth data hcompact (scalar • generator)) point =
        scalar • data.gradient (EnergyGenerator.toSmooth data hcompact generator) point := by
      change data.gradient (fun other => scalar * (EnergyGenerator.toSmooth data hcompact generator : M → ℝ) other) point = _
      simpa only [zero_add] using data.gradient_affine
          ((EnergyGenerator.toSmooth data hcompact generator).property.1.mdifferentiableAt
            (by simp)) 0 scalar
    change drift point * data.tangentNorm point
      (data.gradient (EnergyGenerator.toSmooth data hcompact (scalar • generator)) point) = _
    rw [hgradient, data.tangentNorm_smul, abs_of_nonneg hscalar]
    simp only [EnergyGenerator.gradientSize, smul_eq_mul]
    ring
  · rw [indicator_of_notMem hpoint, indicator_of_notMem hpoint, smul_zero]

theorem homogeneousSource_norm_bound (drift : M → ℝ) (hdrift : Continuous drift) :
    ∃ bound : ℝ≥0, ∀ function : IntrinsicH1 data domain hcompact,
      ‖homogeneousSource data hcompact drift hdrift function‖ ≤ (bound : ℝ) * ‖function‖ := by
  obtain ⟨bound, hbound⟩ := homogeneousSource_lipschitzWith data hcompact drift hdrift
  refine ⟨bound, fun function => ?_⟩
  have h := hbound.dist_le_mul function 0
  simpa only [homogeneousSource_zero, dist_zero_right] using h

end IntrinsicH1

end

end JSPPenrose.ManifoldMixedGraph
