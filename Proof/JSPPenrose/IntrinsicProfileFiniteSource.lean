module

public import JSPPenrose.IntrinsicProfileSource
public import JSPPenrose.IntrinsicWithinGradient

/-! The original profile source on a compact domain only needs one derivative of the prescribed function. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem gradientWithin_norm_continuousOn (data : SmoothInitialData M)
    {region : Set M} (hregion : UniqueMDiffOn (𝓡∂ 3) region)
    {function : M → ℝ} (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function region) :
    ContinuousOn (fun point => data.tangentNorm point (data.gradientWithin region function point)) region := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgradient := data.gradientWithin_contMDiffOn_zero hregion hfunction
  intro point hpoint
  exact ((hgradient point hpoint).inner_bundle (hgradient point hpoint)).continuousWithinAt.sqrt

theorem gradientWithin_eq_gradient_of_uniqueMDiffAt (data : SmoothInitialData M)
    {region : Set M} {function : M → ℝ} {point : M}
    (hregion : UniqueMDiffWithinAt (𝓡∂ 3) region point)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point) :
    data.gradientWithin region function point = data.gradient function point := by
  unfold gradientWithin gradient mvfderivWithin mvfderiv
  rw [mfderivWithin_eq_mfderiv hregion hfunction]

theorem gradientWithin_eq_of_eqOn (data : SmoothInitialData M)
    {region : Set M} {first second : M → ℝ} {point : M}
    (hequal : EqOn first second region) (hpoint : point ∈ region) :
    data.gradientWithin region first point = data.gradientWithin region second point := by
  have hderivative : mvfderivWithin (I := 𝓡∂ 3) first region point =
      mvfderivWithin (I := 𝓡∂ 3) second region point := by
    ext vector
    change mfderivWithin (𝓡∂ 3) 𝓘(ℝ, ℝ) first region point vector =
      mfderivWithin (𝓡∂ 3) 𝓘(ℝ, ℝ) second region point vector
    exact congrArg (fun derivative => derivative vector)
      (mfderivWithin_congr_of_mem (I := 𝓡∂ 3) (I' := 𝓘(ℝ, ℝ))
        (fun other hother => hequal hother) hpoint)
  unfold gradientWithin
  rw [hderivative]

def profileFiniteSourceField (data : SmoothInitialData M) (region : Set M)
    (scale : ℝ) (hscale : 0 < scale) (prescribed function : M → ℝ) (point : M) : ℝ :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  profileTensorSource scale hscale (fun _ : Unit => prescribed point)
    (fun _ => data.secondFundamentalForm point) (fun _ => data.gradientWithin region prescribed point) ()
    (data.gradient function point)

theorem profileFiniteSourceField_continuousOn (data : SmoothInitialData M) (region : Set M)
    (hregion : UniqueMDiffOn (𝓡∂ 3) region) (scale : ℝ) (hscale : 0 < scale)
    (prescribed function : M → ℝ)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed region)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    ContinuousOn (data.profileFiniteSourceField region scale hscale prescribed function) region := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  let weight := data.profileWeight scale hscale prescribed function
  let parameters := fun point => (profileSlope scale (data.profileHeight scale hscale prescribed function point),
    (weight point * data.tangentNorm point (data.gradient function point)) ^ 2)
  have hheight : ContinuousOn (data.profileHeight scale hscale prescribed function) region :=
    (CoupledWarp.profileHeight_contDiff (V := ℝ) scale hscale).continuous.comp_continuousOn
      (hprescribed.continuousOn.prodMk (data.gradientNorm_continuous function hfunction).continuousOn)
  have hlapse : ContinuousOn (fun point => profileLapse scale
      (data.profileHeight scale hscale prescribed function point)) region :=
    (profileLapse_contDiff scale).continuous.comp_continuousOn hheight
  have hnorm : ContinuousOn (fun point => data.tangentNorm point (data.gradient function point)) region :=
    (data.gradientNorm_continuous function hfunction).continuousOn
  have hweight : ContinuousOn weight region := by
    change ContinuousOn (fun point => profileLapse scale
      (data.profileHeight scale hscale prescribed function point) /
        Real.sqrt (1 + profileLapse scale (data.profileHeight scale hscale prescribed function point) ^ 2 *
          data.tangentNorm point (data.gradient function point) ^ 2)) region
    exact hlapse.div (continuousOn_const.add ((hlapse.pow 2).mul (hnorm.pow 2))).sqrt
      (fun point _ => (Real.sqrt_pos.mpr (by positivity)).ne')
  have hparameters : ContinuousOn parameters region :=
    ((profileSlope_contDiff scale).continuous.comp_continuousOn hheight).prodMk
      ((hweight.mul hnorm).pow 2)
  have hdenominator (point : M) : 4 + (parameters point).1 * (parameters point).2 ≠ 0 := by
    have hp := (profileSlope_bounds hscale.le (data.profileHeight scale hscale prescribed function point)).1
    have ha : 0 ≤ (parameters point).2 := sq_nonneg _
    exact ne_of_gt (by nlinarith [mul_nonneg hp ha])
  have hcorrection : ContinuousOn (fun point => profileSourceCorrection (parameters point)) region :=
    (hparameters.fst.add continuousOn_const).div
      (continuousOn_const.add (hparameters.fst.mul hparameters.snd)) (fun point _ => hdenominator point)
  have hdrift : ContinuousOn (fun point => profileSourceDrift (parameters point)) region :=
    ((continuousOn_const.mul hparameters.fst).mul (continuousOn_const.sub hparameters.snd)).div
      (continuousOn_const.add (hparameters.fst.mul hparameters.snd)) (fun point _ => hdenominator point)
  have htrace : Continuous (data.intrinsicTrace data.secondFundamentalForm) :=
    (show ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.intrinsicTrace data.secondFundamentalForm) from
      fun point => data.intrinsicTrace_smoothAt (data.tensor_smooth.contMDiffAt (x := point))).continuous
  have hquadratic : Continuous (fun point => data.secondFundamentalForm point
      (data.gradient function point) (data.gradient function point)) :=
    (show ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun point => data.secondFundamentalForm point
      (data.gradient function point) (data.gradient function point)) from fun point =>
        tensorEvaluation_smoothAt (data.tensor_smooth.contMDiffAt (x := point))
          (data.gradient_smooth (hfunction point)) (data.gradient_smooth (hfunction point))).continuous
  have hprescribedGradient := data.gradientWithin_contMDiffOn_zero hregion hprescribed
  have hfunctionGradient (point : M) := data.gradient_smooth (hfunction point)
  have hpair : ContinuousOn (fun point => data.metric.inner point
      (data.gradientWithin region prescribed point) (data.gradient function point)) region := by
    intro point hpoint
    exact ((hprescribedGradient point hpoint).inner_bundle
      ((hfunctionGradient point).of_le (by simp)).contMDiffWithinAt).continuousWithinAt
  have hequal (point : M) : data.profileFiniteSourceField region scale hscale prescribed function point =
      data.intrinsicTrace data.secondFundamentalForm point -
        profileSourceCorrection (parameters point) *
          (weight point ^ 2 * data.secondFundamentalForm point (data.gradient function point)
            (data.gradient function point)) -
        profileSourceDrift (parameters point) * (weight point * data.metric.inner point
          (data.gradientWithin region prescribed point) (data.gradient function point)) := by
    have hheight : data.profileHeight scale hscale prescribed function point =
        CoupledWarp.profileHeight scale hscale (prescribed point, data.gradient function point) := by
      simp only [SmoothInitialData.profileHeight, data.tangentNorm_eq_bundle_norm, profileHeight_norm]
    have hweightPoint : weight point = fluxWeight (profileLapse scale)
        (CoupledWarp.profileHeight scale hscale (prescribed point, data.gradient function point))
        (data.gradient function point) := by
      simp only [weight, SmoothInitialData.profileWeight, hheight, data.tangentNorm_eq_bundle_norm,
        fluxWeight, heightDenominator]
    unfold profileFiniteSourceField
    rw [profileTensorSource_eq_normalized]
    have metric_pair : data.metric.inner point (data.gradientWithin region prescribed point)
        (data.gradient function point) = inner ℝ (data.gradientWithin region prescribed point)
          (data.gradient function point) := rfl
    simp only [parameters, profileSpatialFlux, scalarFlux, normalizedSlope, norm_smul,
      Real.norm_eq_abs, abs_of_pos (fluxWeight_pos _ (profileLapse_pos scale) _ _), map_smul,
      ContinuousLinearMap.smul_apply, smul_eq_mul, real_inner_smul_right,
      SmoothInitialData.intrinsicTrace, data.tangentNorm_eq_bundle_norm, hheight, hweightPoint, metric_pair]
    ring
  have hfield := funext hequal
  rw [hfield]
  exact ((htrace.continuousOn.sub (hcorrection.mul
      ((hweight.pow 2).mul hquadratic.continuousOn))).sub
        (hdrift.mul (hweight.mul hpair)))

theorem profileFiniteSourceField_eq_on_interior (data : SmoothInitialData M)
    (region : Set M) (scale : ℝ) (hscale : 0 < scale) (prescribed function : M → ℝ)
    {point : M} (hpoint : point ∈ interior region) :
    data.profileFiniteSourceField region scale hscale prescribed function point =
      data.profileSourceField scale hscale prescribed function point := by
  unfold profileFiniteSourceField profileSourceField
  rw [data.gradientWithin_eq_gradient_of_mem_interior region prescribed hpoint]

end

end JSPPenrose.SmoothInitialData

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology NNReal RealInnerProductSpace
open CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance finiteSourceMeasurableSpace : MeasurableSpace M := borel M
local instance finiteSourceBorelSpace : BorelSpace M := ⟨rfl⟩

theorem compact_continuousOn_memLp (data : SmoothInitialData M)
    (compact : Set M) (hcompact : IsCompact compact) (function : M → ℝ)
    (hfunction : ContinuousOn function compact) :
    MemLp (compact.indicator function) 2 data.volume := by
  letI : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  letI : IsFiniteMeasure (data.volume.restrict compact) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcompact.measure_lt_top⟩
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hfunction
  have hmem : MemLp function 2 (data.volume.restrict compact) :=
    MemLp.of_bound (hfunction.aestronglyMeasurable hcompact.measurableSet) bound (by
      filter_upwards [ae_restrict_mem hcompact.measurableSet] with point hpoint
      exact hbound point hpoint)
  exact (memLp_indicator_iff_restrict hcompact.measurableSet.nullMeasurableSet).mpr hmem

namespace EnergyGenerator

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
  (region : Set M) (hregion : UniqueMDiffOn (𝓡∂ 3) region)
  (hinside : closure domain ⊆ region)
  (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
  (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed region)

def profileSourceWithin (function : EnergyGenerator data domain hcompact) : Lp ℝ 2 data.volume :=
  (compact_continuousOn_memLp data (closure domain) hcompact
    (data.profileFiniteSourceField region scale hscale prescribed (toSmooth data hcompact function))
    ((data.profileFiniteSourceField_continuousOn region hregion scale hscale prescribed _
      hprescribed (toSmooth data hcompact function).property.1).mono hinside)).toLp
        ((closure domain).indicator
          (data.profileFiniteSourceField region scale hscale prescribed (toSmooth data hcompact function)))

theorem profileSourceWithin_ae (function : EnergyGenerator data domain hcompact) :
    (profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed function : M → ℝ)
      =ᵐ[data.volume] (closure domain).indicator
        (data.profileFiniteSourceField region scale hscale prescribed (toSmooth data hcompact function)) :=
  (compact_continuousOn_memLp data (closure domain) hcompact _
    ((data.profileFiniteSourceField_continuousOn region hregion scale hscale prescribed _
      hprescribed (toSmooth data hcompact function).property.1).mono hinside)).coeFn_toLp

theorem profileSourceWithin_lipschitz : ∃ constant : ℝ≥0,
    LipschitzWith constant (profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed) := by
  obtain ⟨tensorBound, htensorBound, htensor⟩ := data.exists_compact_tensor_pair_bound (closure domain) hcompact
  obtain ⟨rawGradientBound, hgradientBound⟩ := hcompact.exists_bound_of_continuousOn
    ((data.gradientWithin_norm_continuousOn hregion hprescribed).mono hinside)
  let gradientBound := max rawGradientBound 0
  have hgradient (point : M) (hpoint : point ∈ closure domain) :
      data.tangentNorm point (data.gradientWithin region prescribed point) ≤ gradientBound := by
    have hbound : |data.tangentNorm point (data.gradientWithin region prescribed point)| ≤ rawGradientBound := by
      simpa only [Real.norm_eq_abs] using hgradientBound point hpoint
    exact (le_abs_self _).trans (hbound.trans (le_max_left _ _))
  obtain ⟨constant, hconstant⟩ := exists_profileTensorSource_slope_lipschitz scale hscale
    tensorBound gradientBound htensorBound.le (le_max_right _ _)
  refine ⟨constant, LipschitzWith.of_dist_le_mul (fun first second => ?_)⟩
  have hLp : ‖profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed first -
      profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed second‖ ≤
      constant * ‖gradientSizeLp data hcompact (first - second)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [profileSourceWithin_ae data hcompact region hregion hinside scale hscale prescribed hprescribed first,
      profileSourceWithin_ae data hcompact region hregion hinside scale hscale prescribed hprescribed second,
      Lp.coeFn_sub (profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed first)
        (profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed second),
      gradientSizeLp_ae data hcompact (first - second)] with point hfirst hsecond hsub hsize
    rw [hsub, Pi.sub_apply, hfirst, hsecond, hsize, Real.norm_eq_abs]
    by_cases hpoint : point ∈ closure domain
    · rw [indicator_of_mem hpoint, indicator_of_mem hpoint, Real.norm_eq_abs,
        gradientSize, abs_of_nonneg (data.tangentNorm_nonneg _ _)]
      letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      have pair_bound (u v : SpatialTangent point) :
          |data.secondFundamentalForm point u v| ≤ tensorBound * ‖u‖ * ‖v‖ := by
        simpa only [data.tangentNorm_eq_bundle_norm] using (htensor point hpoint u v)
      have hfield := hconstant (SpatialTangent point) (data.secondFundamentalForm point)
        pair_bound (data.gradientWithin region prescribed point)
        (by simpa only [data.tangentNorm_eq_bundle_norm] using (hgradient point hpoint)) (prescribed point)
      have h := hfield.norm_sub_le
        (data.gradient (toSmooth data hcompact first) point)
        (data.gradient (toSmooth data hcompact second) point)
      have hdifference := data.gradient_sub _ _ (toSmooth data hcompact first).property.1
        (toSmooth data hcompact second).property.1 point
      change data.gradient (toSmooth data hcompact (first - second)) point = _ at hdifference
      change |data.profileFiniteSourceField region scale hscale prescribed (toSmooth data hcompact first) point -
        data.profileFiniteSourceField region scale hscale prescribed (toSmooth data hcompact second) point| ≤
        constant * ‖data.gradient (toSmooth data hcompact (first - second)) point‖
      rw [hdifference]
      simpa only [SmoothInitialData.profileFiniteSourceField, Real.norm_eq_abs] using h
    · rw [indicator_of_notMem hpoint, indicator_of_notMem hpoint, sub_self, abs_zero]
      exact mul_nonneg constant.coe_nonneg (norm_nonneg _)
  simpa only [dist_eq_norm] using hLp.trans
    (mul_le_mul_of_nonneg_left (gradientSizeLp_norm_le data hcompact (first - second)) constant.coe_nonneg)

theorem exists_profileSourceWithin_pointwise_bound : ∃ bound ≥ (0 : ℝ),
    ∀ function : EnergyGenerator data domain hcompact,
      ∀ᵐ point ∂data.volume,
        |profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed function point| ≤
          (closure domain).indicator (fun _ : M => bound) point := by
  obtain ⟨tensorBound, htensorBound, htensor⟩ := data.exists_compact_tensor_pair_bound (closure domain) hcompact
  obtain ⟨rawGradientBound, hgradientBound⟩ := hcompact.exists_bound_of_continuousOn
    ((data.gradientWithin_norm_continuousOn hregion hprescribed).mono hinside)
  let gradientBound := max rawGradientBound 0
  let bound := 4 * tensorBound + scale * gradientBound
  refine ⟨bound, by dsimp only [bound, gradientBound]; positivity, fun function => ?_⟩
  filter_upwards [profileSourceWithin_ae data hcompact region hregion hinside scale hscale prescribed hprescribed function]
    with point hsource
  rw [hsource]
  by_cases hpoint : point ∈ closure domain
  · rw [indicator_of_mem hpoint, indicator_of_mem hpoint]
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    have hgradient : ‖data.gradientWithin region prescribed point‖ ≤ gradientBound := by
      have hbound : |data.tangentNorm point (data.gradientWithin region prescribed point)| ≤ rawGradientBound := by
        simpa only [Real.norm_eq_abs] using hgradientBound point hpoint
      simpa only [data.tangentNorm_eq_bundle_norm] using
        (le_abs_self _).trans (hbound.trans (le_max_left _ _))
    have hdimension : Module.finrank ℝ (SpatialTangent point) = 3 := by
      change Module.finrank ℝ SpatialPoint = 3
      simp [SpatialPoint]
    have h := profileTensorSource_pair_bound scale hscale (prescribed point)
      (data.secondFundamentalForm point) (data.gradientWithin region prescribed point) tensorBound gradientBound htensorBound.le
      (fun u v => by simpa only [data.tangentNorm_eq_bundle_norm] using (htensor point hpoint u v))
      hgradient (data.gradient (toSmooth data hcompact function) point)
    norm_num only [hdimension, Nat.cast_ofNat] at h
    exact h
  · simp only [indicator_of_notMem hpoint, abs_zero, le_refl]

theorem exists_profileSourceWithin_bound : ∃ bound ≥ (0 : ℝ),
    ∀ function : EnergyGenerator data domain hcompact,
      ‖profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed function‖ ≤ bound := by
  obtain ⟨bound, hnonnegative, hbound⟩ := exists_profileSourceWithin_pointwise_bound
    data hcompact region hregion hinside scale hscale prescribed hprescribed
  let majorant := compactRestrictionLp data (closure domain) hcompact (fun _ : M => bound) continuous_const
  refine ⟨‖majorant‖, norm_nonneg _, fun function => ?_⟩
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hbound function,
    compactRestrictionLp_ae data (closure domain) hcompact (fun _ : M => bound) continuous_const]
    with point hsource hmajorant
  rw [Real.norm_eq_abs, hmajorant, Real.norm_eq_abs]
  exact hsource.trans (le_abs_self _)

end EnergyGenerator

namespace IntrinsicH1

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
  (region : Set M) (hregion : UniqueMDiffOn (𝓡∂ 3) region)
  (hinside : closure domain ⊆ region)
  (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
  (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed region)

def profileSourceWithin : IntrinsicH1 data domain hcompact → Lp ℝ 2 data.volume :=
  UniformSpace.Completion.extension (EnergyGenerator.profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed)

theorem profileSourceWithin_lipschitz : ∃ constant : ℝ≥0,
    LipschitzWith constant (profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed) := by
  obtain ⟨constant, hconstant⟩ := EnergyGenerator.profileSourceWithin_lipschitz
    data hcompact region hregion hinside scale hscale prescribed hprescribed
  exact ⟨constant, hconstant.completion_extension⟩

theorem profileSourceWithin_continuous : Continuous (profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed) := by
  obtain ⟨constant, hconstant⟩ := profileSourceWithin_lipschitz data hcompact region hregion hinside scale hscale prescribed hprescribed
  exact hconstant.continuous

theorem profileSourceWithin_coe (function : EnergyGenerator data domain hcompact) :
    profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed function =
      EnergyGenerator.profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed function := by
  obtain ⟨constant, hconstant⟩ := EnergyGenerator.profileSourceWithin_lipschitz
    data hcompact region hregion hinside scale hscale prescribed hprescribed
  exact UniformSpace.Completion.extension_coe hconstant.uniformContinuous function

theorem profileSourceWithin_coe_ae (function : EnergyGenerator data domain hcompact) :
    (profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed function : M → ℝ) =ᵐ[data.volume]
      (closure domain).indicator
        (data.profileFiniteSourceField region scale hscale prescribed (EnergyGenerator.toSmooth data hcompact function)) := by
  rw [profileSourceWithin_coe]
  exact EnergyGenerator.profileSourceWithin_ae data hcompact region hregion hinside scale hscale prescribed hprescribed function

theorem exists_profileSourceWithin_bound : ∃ bound ≥ (0 : ℝ),
    ∀ function : IntrinsicH1 data domain hcompact,
      ‖profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed function‖ ≤ bound := by
  obtain ⟨bound, hnonnegative, hbound⟩ := EnergyGenerator.exists_profileSourceWithin_bound
    data hcompact region hregion hinside scale hscale prescribed hprescribed
  refine ⟨bound, hnonnegative, fun function => ?_⟩
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · exact isClosed_le (profileSourceWithin_continuous data hcompact region hregion hinside scale hscale prescribed hprescribed).norm
      continuous_const
  · intro generator
    simpa only [profileSourceWithin_coe] using hbound generator

theorem exists_profileSourceWithin_ae_bound : ∃ bound ≥ (0 : ℝ),
    ∀ function : IntrinsicH1 data domain hcompact,
      ∀ᵐ point ∂data.volume,
        |profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed function point| ≤ bound := by
  obtain ⟨bound, hnonnegative, hbound⟩ := EnergyGenerator.exists_profileSourceWithin_pointwise_bound
    data hcompact region hregion hinside scale hscale prescribed hprescribed
  let majorant := compactRestrictionLp data (closure domain) hcompact (fun _ : M => bound) continuous_const
  have hmajorant : (majorant : M → ℝ) =ᵐ[data.volume]
      (closure domain).indicator (fun _ : M => bound) := compactRestrictionLp_ae data (closure domain) hcompact _ _
  have hupper (function : IntrinsicH1 data domain hcompact) :
      profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed function ≤ majorant := by
    refine UniformSpace.Completion.induction_on function ?_ ?_
    · exact isClosed_le (profileSourceWithin_continuous data hcompact region hregion hinside scale hscale prescribed hprescribed) continuous_const
    · intro generator
      apply (Lp.coeFn_le _ _).mp
      filter_upwards [hbound generator, hmajorant] with point hsource hmajorantPoint
      simpa only [profileSourceWithin_coe, hmajorantPoint] using (le_abs_self _).trans hsource
  have hlower (function : IntrinsicH1 data domain hcompact) :
      -majorant ≤ profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed function := by
    refine UniformSpace.Completion.induction_on function ?_ ?_
    · exact isClosed_le continuous_const (profileSourceWithin_continuous data hcompact region hregion hinside scale hscale prescribed hprescribed)
    · intro generator
      apply (Lp.coeFn_le _ _).mp
      filter_upwards [hbound generator, hmajorant, Lp.coeFn_neg majorant] with point hsource hmajorantPoint hnegative
      rw [hnegative, Pi.neg_apply, hmajorantPoint, profileSourceWithin_coe]
      exact (abs_le.mp hsource).1
  refine ⟨bound, hnonnegative, fun function => ?_⟩
  filter_upwards [(Lp.coeFn_le _ _).mpr (hupper function),
    (Lp.coeFn_le _ _).mpr (hlower function), hmajorant, Lp.coeFn_neg majorant]
    with point hupperPoint hlowerPoint hmajorantPoint hnegative
  rw [hnegative, Pi.neg_apply, hmajorantPoint] at hlowerPoint
  rw [hmajorantPoint] at hupperPoint
  have hindicator : (closure domain).indicator (fun _ : M => bound) point ≤ bound := by
    by_cases hpoint : point ∈ closure domain
    · simp only [indicator_of_mem hpoint, le_refl]
    · simpa only [indicator_of_notMem hpoint] using hnonnegative
  exact (abs_le.mpr ⟨hlowerPoint, hupperPoint⟩).trans hindicator

theorem profileSourceWithin_eq_profileSource
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ prescribed)
    (function : IntrinsicH1 data domain hcompact) :
    profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed function =
      profileSource data hcompact scale hscale prescribed hsmooth function := by
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · exact isClosed_eq
      (profileSourceWithin_continuous data hcompact region hregion hinside scale hscale prescribed hprescribed)
      (profileSource_continuous data hcompact scale hscale prescribed hsmooth)
  · intro generator
    rw [profileSourceWithin_coe, profileSource_coe]
    apply Lp.ext
    filter_upwards [EnergyGenerator.profileSourceWithin_ae data hcompact region hregion hinside scale hscale
      prescribed hprescribed generator,
      EnergyGenerator.profileSource_ae data hcompact scale hscale prescribed hsmooth generator]
      with point hfirst hsecond
    rw [hfirst, hsecond]
    by_cases hpoint : point ∈ closure domain
    · rw [indicator_of_mem hpoint, indicator_of_mem hpoint]
      unfold SmoothInitialData.profileFiniteSourceField SmoothInitialData.profileSourceField
      rw [data.gradientWithin_eq_gradient_of_uniqueMDiffAt (hregion point (hinside hpoint))
        ((hsmooth point).mdifferentiableAt (by simp))]
    · rw [indicator_of_notMem hpoint, indicator_of_notMem hpoint]

theorem profileSourceWithin_congr_prescribed
    {other : M → ℝ} (hother : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 other region)
    (hequal : EqOn prescribed other region) (function : IntrinsicH1 data domain hcompact) :
    profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed function =
      profileSourceWithin data hcompact region hregion hinside scale hscale other hother function := by
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · exact isClosed_eq
      (profileSourceWithin_continuous data hcompact region hregion hinside scale hscale prescribed hprescribed)
      (profileSourceWithin_continuous data hcompact region hregion hinside scale hscale other hother)
  · intro generator
    rw [profileSourceWithin_coe, profileSourceWithin_coe]
    apply Lp.ext
    filter_upwards [EnergyGenerator.profileSourceWithin_ae data hcompact region hregion hinside scale hscale
      prescribed hprescribed generator,
      EnergyGenerator.profileSourceWithin_ae data hcompact region hregion hinside scale hscale
        other hother generator] with point hfirst hsecond
    rw [hfirst, hsecond]
    by_cases hpoint : point ∈ closure domain
    · rw [indicator_of_mem hpoint, indicator_of_mem hpoint]
      unfold SmoothInitialData.profileFiniteSourceField
      rw [hequal (hinside hpoint), data.gradientWithin_eq_of_eqOn hequal (hinside hpoint)]
    · rw [indicator_of_notMem hpoint, indicator_of_notMem hpoint]

end IntrinsicH1

end

end JSPPenrose.ManifoldMixedGraph
