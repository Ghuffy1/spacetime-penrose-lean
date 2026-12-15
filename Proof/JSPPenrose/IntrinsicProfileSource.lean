module

public import JSPPenrose.IntrinsicProfileFlux
public import JSPPenrose.ProfileTensorSourceLipschitz
public import JSPPenrose.IntrinsicScalarSource
public import JSPPenrose.JangTensorGlobalBound
public import JSPPenrose.GradientDecay
public import Mathlib.MeasureTheory.Function.LpOrder

/-! The original tensor source extends to L2 on the intrinsic energy completion. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

def profileSourceField (data : SmoothInitialData M) (scale : ℝ) (hscale : 0 < scale)
    (prescribed function : M → ℝ) (point : M) : ℝ :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  profileTensorSource scale hscale (fun _ : Unit => prescribed point)
    (fun _ => data.secondFundamentalForm point) (fun _ => data.gradient prescribed point) ()
    (data.gradient function point)

theorem profileSourceField_formula (data : SmoothInitialData M) (scale : ℝ) (hscale : 0 < scale)
    (prescribed function : M → ℝ) (point : M) :
    data.profileSourceField scale hscale prescribed function point =
      let weight := data.profileWeight scale hscale prescribed function point
      let parameters := (profileSlope scale (data.profileHeight scale hscale prescribed function point),
        (weight * data.tangentNorm point (data.gradient function point)) ^ 2)
      data.intrinsicTrace data.secondFundamentalForm point -
        profileSourceCorrection parameters *
          (weight ^ 2 * data.secondFundamentalForm point
            (data.gradient function point) (data.gradient function point)) -
        profileSourceDrift parameters * (weight * data.metric.inner point
          (data.gradient prescribed point) (data.gradient function point)) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hheight : data.profileHeight scale hscale prescribed function point =
      CoupledWarp.profileHeight scale hscale (prescribed point, data.gradient function point) := by
    simp only [SmoothInitialData.profileHeight, data.tangentNorm_eq_bundle_norm, profileHeight_norm]
  have hweight : data.profileWeight scale hscale prescribed function point =
      fluxWeight (profileLapse scale)
        (CoupledWarp.profileHeight scale hscale (prescribed point, data.gradient function point))
        (data.gradient function point) := by
    simp only [SmoothInitialData.profileWeight, hheight, data.tangentNorm_eq_bundle_norm,
      fluxWeight, heightDenominator]
  unfold profileSourceField
  rw [profileTensorSource_eq_normalized]
  have metric_pair : data.metric.inner point (data.gradient prescribed point)
      (data.gradient function point) = inner ℝ (data.gradient prescribed point)
        (data.gradient function point) := rfl
  simp only [profileSpatialFlux, scalarFlux, normalizedSlope, norm_smul, Real.norm_eq_abs,
    abs_of_pos (fluxWeight_pos _ (profileLapse_pos scale) _ _), map_smul,
    ContinuousLinearMap.smul_apply, smul_eq_mul, real_inner_smul_right,
    SmoothInitialData.intrinsicTrace, data.tangentNorm_eq_bundle_norm, hheight, hweight, metric_pair]
  ring

theorem profileSourceField_continuous (data : SmoothInitialData M) (scale : ℝ) (hscale : 0 < scale)
    (prescribed function : M → ℝ)
    (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ prescribed)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    Continuous (data.profileSourceField scale hscale prescribed function) := by
  have hheight := data.profileHeight_continuous scale hscale prescribed function hprescribed.continuous hfunction
  have hweight := data.profileWeight_continuous scale hscale prescribed function hprescribed.continuous hfunction
  have hnorm := data.gradientNorm_continuous function hfunction
  let parameters := fun point =>
    (profileSlope scale (data.profileHeight scale hscale prescribed function point),
      (data.profileWeight scale hscale prescribed function point *
        data.tangentNorm point (data.gradient function point)) ^ 2)
  have hparameters : Continuous parameters :=
    ((profileSlope_contDiff scale).continuous.comp hheight).prodMk ((hweight.mul hnorm).pow 2)
  have hdenominator (point : M) : 4 + (parameters point).1 * (parameters point).2 ≠ 0 := by
    apply ne_of_gt
    have hp := (profileSlope_bounds hscale.le (data.profileHeight scale hscale prescribed function point)).1
    have ha : 0 ≤ (parameters point).2 := sq_nonneg _
    nlinarith [mul_nonneg hp ha]
  have hcorrection : Continuous (fun point => profileSourceCorrection (parameters point)) :=
    (hparameters.fst.add continuous_const).div
      (continuous_const.add (hparameters.fst.mul hparameters.snd)) hdenominator
  have hdrift : Continuous (fun point => profileSourceDrift (parameters point)) :=
    ((continuous_const.mul hparameters.fst).mul (continuous_const.sub hparameters.snd)).div
      (continuous_const.add (hparameters.fst.mul hparameters.snd)) hdenominator
  have htrace : Continuous (data.intrinsicTrace data.secondFundamentalForm) :=
    (show ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.intrinsicTrace data.secondFundamentalForm) from
      fun point => data.intrinsicTrace_smoothAt (data.tensor_smooth.contMDiffAt (x := point))).continuous
  have hquadratic : Continuous (fun point => data.secondFundamentalForm point
      (data.gradient function point) (data.gradient function point)) := by
    have hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun point => data.secondFundamentalForm point
        (data.gradient function point) (data.gradient function point)) := by
      intro point
      exact tensorEvaluation_smoothAt (data.tensor_smooth.contMDiffAt (x := point))
        (data.gradient_smooth (hfunction point)) (data.gradient_smooth (hfunction point))
    exact hsmooth.continuous
  have hpair := ManifoldMixedGraph.scalarGradientPairingDensity_continuous
    data prescribed function hprescribed hfunction
  have hequal : data.profileSourceField scale hscale prescribed function = fun point =>
      data.intrinsicTrace data.secondFundamentalForm point -
        profileSourceCorrection (parameters point) *
          (data.profileWeight scale hscale prescribed function point ^ 2 *
            data.secondFundamentalForm point (data.gradient function point) (data.gradient function point)) -
        profileSourceDrift (parameters point) *
          (data.profileWeight scale hscale prescribed function point *
            ManifoldMixedGraph.scalarGradientPairingDensity data prescribed function point) := by
    funext point
    exact data.profileSourceField_formula scale hscale prescribed function point
  rw [hequal]
  exact (htrace.sub (hcorrection.mul ((hweight.pow 2).mul hquadratic))).sub
    (hdrift.mul (hweight.mul hpair))

end

end JSPPenrose.SmoothInitialData

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology NNReal RealInnerProductSpace
open CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicProfileSourceMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicProfileSourceBorelSpace : BorelSpace M := ⟨rfl⟩

namespace EnergyGenerator

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
  (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
  (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ prescribed)

def profileSource (function : EnergyGenerator data domain hcompact) : Lp ℝ 2 data.volume :=
  compactRestrictionLp data (closure domain) hcompact
    (data.profileSourceField scale hscale prescribed (toSmooth data hcompact function))
    (data.profileSourceField_continuous scale hscale prescribed _ hprescribed
      (toSmooth data hcompact function).property.1)

theorem profileSource_ae (function : EnergyGenerator data domain hcompact) :
    (profileSource data hcompact scale hscale prescribed hprescribed function : M → ℝ) =ᵐ[data.volume]
      (closure domain).indicator
        (data.profileSourceField scale hscale prescribed (toSmooth data hcompact function)) :=
  compactRestrictionLp_ae data (closure domain) hcompact _ _

theorem profileSource_lipschitz : ∃ constant : ℝ≥0,
    LipschitzWith constant (profileSource data hcompact scale hscale prescribed hprescribed) := by
  obtain ⟨tensorBound, htensorBound, htensor⟩ := data.exists_compact_tensor_pair_bound (closure domain) hcompact
  obtain ⟨rawGradientBound, hgradientBound⟩ := hcompact.exists_bound_of_continuousOn
    (data.gradientNorm_continuous prescribed hprescribed).continuousOn
  let gradientBound := max rawGradientBound 0
  have hgradient (point : M) (hpoint : point ∈ closure domain) :
      data.tangentNorm point (data.gradient prescribed point) ≤ gradientBound := by
    have hbound : |data.tangentNorm point (data.gradient prescribed point)| ≤ rawGradientBound := by
      simpa only [Real.norm_eq_abs] using hgradientBound point hpoint
    exact (le_abs_self _).trans (hbound.trans (le_max_left _ _))
  obtain ⟨constant, hconstant⟩ := exists_profileTensorSource_slope_lipschitz scale hscale
    tensorBound gradientBound htensorBound.le (le_max_right _ _)
  refine ⟨constant, LipschitzWith.of_dist_le_mul (fun first second => ?_)⟩
  have hLp : ‖profileSource data hcompact scale hscale prescribed hprescribed first -
      profileSource data hcompact scale hscale prescribed hprescribed second‖ ≤
      constant * ‖gradientSizeLp data hcompact (first - second)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [profileSource_ae data hcompact scale hscale prescribed hprescribed first,
      profileSource_ae data hcompact scale hscale prescribed hprescribed second,
      Lp.coeFn_sub (profileSource data hcompact scale hscale prescribed hprescribed first)
        (profileSource data hcompact scale hscale prescribed hprescribed second),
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
        pair_bound (data.gradient prescribed point)
        (by simpa only [data.tangentNorm_eq_bundle_norm] using (hgradient point hpoint)) (prescribed point)
      have h := hfield.norm_sub_le
        (data.gradient (toSmooth data hcompact first) point)
        (data.gradient (toSmooth data hcompact second) point)
      have hdifference := data.gradient_sub _ _ (toSmooth data hcompact first).property.1
        (toSmooth data hcompact second).property.1 point
      change data.gradient (toSmooth data hcompact (first - second)) point = _ at hdifference
      change |data.profileSourceField scale hscale prescribed (toSmooth data hcompact first) point -
        data.profileSourceField scale hscale prescribed (toSmooth data hcompact second) point| ≤
        constant * ‖data.gradient (toSmooth data hcompact (first - second)) point‖
      rw [hdifference]
      simpa only [SmoothInitialData.profileSourceField, Real.norm_eq_abs] using h
    · rw [indicator_of_notMem hpoint, indicator_of_notMem hpoint, sub_self, abs_zero]
      exact mul_nonneg constant.coe_nonneg (norm_nonneg _)
  simpa only [dist_eq_norm] using hLp.trans
    (mul_le_mul_of_nonneg_left (gradientSizeLp_norm_le data hcompact (first - second)) constant.coe_nonneg)

theorem exists_profileSource_pointwise_bound : ∃ bound ≥ (0 : ℝ),
    ∀ function : EnergyGenerator data domain hcompact,
      ∀ᵐ point ∂data.volume,
        |profileSource data hcompact scale hscale prescribed hprescribed function point| ≤
          (closure domain).indicator (fun _ : M => bound) point := by
  obtain ⟨tensorBound, htensorBound, htensor⟩ := data.exists_compact_tensor_pair_bound (closure domain) hcompact
  obtain ⟨rawGradientBound, hgradientBound⟩ := hcompact.exists_bound_of_continuousOn
    (data.gradientNorm_continuous prescribed hprescribed).continuousOn
  let gradientBound := max rawGradientBound 0
  let bound := 4 * tensorBound + scale * gradientBound
  refine ⟨bound, by dsimp only [bound, gradientBound]; positivity, fun function => ?_⟩
  filter_upwards [profileSource_ae data hcompact scale hscale prescribed hprescribed function]
    with point hsource
  rw [hsource]
  by_cases hpoint : point ∈ closure domain
  · rw [indicator_of_mem hpoint, indicator_of_mem hpoint]
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    have hgradient : ‖data.gradient prescribed point‖ ≤ gradientBound := by
      have hbound : |data.tangentNorm point (data.gradient prescribed point)| ≤ rawGradientBound := by
        simpa only [Real.norm_eq_abs] using hgradientBound point hpoint
      simpa only [data.tangentNorm_eq_bundle_norm] using
        (le_abs_self _).trans (hbound.trans (le_max_left _ _))
    have hdimension : Module.finrank ℝ (SpatialTangent point) = 3 := by
      change Module.finrank ℝ SpatialPoint = 3
      simp [SpatialPoint]
    have pair_bound (u v : SpatialTangent point) :
        |data.secondFundamentalForm point u v| ≤ tensorBound * ‖u‖ * ‖v‖ := by
      simpa only [data.tangentNorm_eq_bundle_norm] using (htensor point hpoint u v)
    have h := profileTensorSource_pair_bound scale hscale (prescribed point)
      (data.secondFundamentalForm point) (data.gradient prescribed point) tensorBound gradientBound htensorBound.le
      pair_bound hgradient (data.gradient (toSmooth data hcompact function) point)
    norm_num only [hdimension, Nat.cast_ofNat] at h
    exact h
  · simp only [indicator_of_notMem hpoint, abs_zero, le_refl]

theorem exists_profileSource_bound : ∃ bound ≥ (0 : ℝ),
    ∀ function : EnergyGenerator data domain hcompact,
      ‖profileSource data hcompact scale hscale prescribed hprescribed function‖ ≤ bound := by
  obtain ⟨bound, hnonnegative, hbound⟩ := exists_profileSource_pointwise_bound
    data hcompact scale hscale prescribed hprescribed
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
  (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
  (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ prescribed)

def profileSource : IntrinsicH1 data domain hcompact → Lp ℝ 2 data.volume :=
  UniformSpace.Completion.extension (EnergyGenerator.profileSource data hcompact scale hscale prescribed hprescribed)

theorem profileSource_lipschitz : ∃ constant : ℝ≥0,
    LipschitzWith constant (profileSource data hcompact scale hscale prescribed hprescribed) := by
  obtain ⟨constant, hconstant⟩ := EnergyGenerator.profileSource_lipschitz
    data hcompact scale hscale prescribed hprescribed
  exact ⟨constant, hconstant.completion_extension⟩

theorem profileSource_continuous : Continuous (profileSource data hcompact scale hscale prescribed hprescribed) := by
  obtain ⟨constant, hconstant⟩ := profileSource_lipschitz data hcompact scale hscale prescribed hprescribed
  exact hconstant.continuous

theorem profileSource_coe (function : EnergyGenerator data domain hcompact) :
    profileSource data hcompact scale hscale prescribed hprescribed function =
      EnergyGenerator.profileSource data hcompact scale hscale prescribed hprescribed function := by
  obtain ⟨constant, hconstant⟩ := EnergyGenerator.profileSource_lipschitz
    data hcompact scale hscale prescribed hprescribed
  exact UniformSpace.Completion.extension_coe hconstant.uniformContinuous function

theorem profileSource_coe_ae (function : EnergyGenerator data domain hcompact) :
    (profileSource data hcompact scale hscale prescribed hprescribed function : M → ℝ) =ᵐ[data.volume]
      (closure domain).indicator
        (data.profileSourceField scale hscale prescribed (EnergyGenerator.toSmooth data hcompact function)) := by
  rw [profileSource_coe]
  exact EnergyGenerator.profileSource_ae data hcompact scale hscale prescribed hprescribed function

theorem exists_profileSource_bound : ∃ bound ≥ (0 : ℝ),
    ∀ function : IntrinsicH1 data domain hcompact,
      ‖profileSource data hcompact scale hscale prescribed hprescribed function‖ ≤ bound := by
  obtain ⟨bound, hnonnegative, hbound⟩ := EnergyGenerator.exists_profileSource_bound
    data hcompact scale hscale prescribed hprescribed
  refine ⟨bound, hnonnegative, fun function => ?_⟩
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · exact isClosed_le (profileSource_continuous data hcompact scale hscale prescribed hprescribed).norm
      continuous_const
  · intro generator
    simpa only [profileSource_coe] using hbound generator

theorem exists_profileSource_ae_bound : ∃ bound ≥ (0 : ℝ),
    ∀ function : IntrinsicH1 data domain hcompact,
      ∀ᵐ point ∂data.volume,
        |profileSource data hcompact scale hscale prescribed hprescribed function point| ≤ bound := by
  obtain ⟨bound, hnonnegative, hbound⟩ := EnergyGenerator.exists_profileSource_pointwise_bound
    data hcompact scale hscale prescribed hprescribed
  let majorant := compactRestrictionLp data (closure domain) hcompact (fun _ : M => bound) continuous_const
  have hmajorant : (majorant : M → ℝ) =ᵐ[data.volume]
      (closure domain).indicator (fun _ : M => bound) := compactRestrictionLp_ae data (closure domain) hcompact _ _
  have hupper (function : IntrinsicH1 data domain hcompact) :
      profileSource data hcompact scale hscale prescribed hprescribed function ≤ majorant := by
    refine UniformSpace.Completion.induction_on function ?_ ?_
    · exact isClosed_le (profileSource_continuous data hcompact scale hscale prescribed hprescribed) continuous_const
    · intro generator
      apply (Lp.coeFn_le _ _).mp
      filter_upwards [hbound generator, hmajorant] with point hsource hmajorantPoint
      simpa only [profileSource_coe, hmajorantPoint] using (le_abs_self _).trans hsource
  have hlower (function : IntrinsicH1 data domain hcompact) :
      -majorant ≤ profileSource data hcompact scale hscale prescribed hprescribed function := by
    refine UniformSpace.Completion.induction_on function ?_ ?_
    · exact isClosed_le continuous_const (profileSource_continuous data hcompact scale hscale prescribed hprescribed)
    · intro generator
      apply (Lp.coeFn_le _ _).mp
      filter_upwards [hbound generator, hmajorant, Lp.coeFn_neg majorant] with point hsource hmajorantPoint hnegative
      rw [hnegative, Pi.neg_apply, hmajorantPoint, profileSource_coe]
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

end IntrinsicH1

end

end JSPPenrose.ManifoldMixedGraph
