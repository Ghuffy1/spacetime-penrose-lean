module

public import JSPPenrose.IntrinsicGradientMagnitude
public import JSPPenrose.JangFluxMonotonicity
public import Mathlib.Topology.MetricSpace.Completion
public import JSPPenrose.CoupledSpatialFlux

/-! The actual frozen-profile flux on the intrinsic smooth-generator completion. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open scoped ContDiff RealInnerProductSpace

theorem profileHeight_norm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (scale : ℝ) (hscale : 0 < scale) (value : ℝ) (slope : V) :
    profileHeight (V := ℝ) scale hscale (value, ‖slope‖) =
      profileHeight scale hscale (value, slope) := by
  apply profileHeight_unique scale hscale (value, slope)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg slope)] using
    profileHeight_equation (V := ℝ) scale hscale (value, ‖slope‖)

end

end JSPPenrose.CoupledWarp

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

def profileHeight (data : SmoothInitialData M) (scale : ℝ) (hscale : 0 < scale)
    (prescribed function : M → ℝ) (point : M) : ℝ :=
  CoupledWarp.profileHeight (V := ℝ) scale hscale
    (prescribed point, data.tangentNorm point (data.gradient function point))

def profileWeight (data : SmoothInitialData M) (scale : ℝ) (hscale : 0 < scale)
    (prescribed function : M → ℝ) (point : M) : ℝ :=
  profileLapse scale (data.profileHeight scale hscale prescribed function point) /
    Real.sqrt (1 + profileLapse scale (data.profileHeight scale hscale prescribed function point) ^ 2 *
      data.tangentNorm point (data.gradient function point) ^ 2)

def profileFlux (data : SmoothInitialData M) (scale : ℝ) (hscale : 0 < scale)
    (prescribed function : M → ℝ) : SpatialVectorField M := fun point =>
  data.profileWeight scale hscale prescribed function point • data.gradient function point

theorem profileHeight_continuous (data : SmoothInitialData M) (scale : ℝ) (hscale : 0 < scale)
    (prescribed function : M → ℝ) (hprescribed : Continuous prescribed)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    Continuous (data.profileHeight scale hscale prescribed function) :=
  (CoupledWarp.profileHeight_contDiff (V := ℝ) scale hscale).continuous.comp
    (hprescribed.prodMk (data.gradientNorm_continuous function hfunction))

theorem profileWeight_continuous (data : SmoothInitialData M) (scale : ℝ) (hscale : 0 < scale)
    (prescribed function : M → ℝ) (hprescribed : Continuous prescribed)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    Continuous (data.profileWeight scale hscale prescribed function) := by
  have hlapse := (profileLapse_contDiff scale).continuous.comp
    (data.profileHeight_continuous scale hscale prescribed function hprescribed hfunction)
  have hnorm := data.gradientNorm_continuous function hfunction
  have hdenominator : Continuous (fun point =>
      1 + profileLapse scale (data.profileHeight scale hscale prescribed function point) ^ 2 *
        data.tangentNorm point (data.gradient function point) ^ 2) :=
    continuous_const.add ((hlapse.pow 2).mul (hnorm.pow 2))
  exact hlapse.div hdenominator.sqrt
    (fun point => (Real.sqrt_pos.mpr (by positivity)).ne')

theorem profileHeight_equation (data : SmoothInitialData M) (scale : ℝ) (hscale : 0 < scale)
    (prescribed function : M → ℝ) (point : M) :
    heightResidual (profileLapse scale) (data.tangentNorm point (data.gradient function point) ^ 2)
      (data.profileHeight scale hscale prescribed function point) = prescribed point := by
  have h := CoupledWarp.profileHeight_equation (V := ℝ) scale hscale
    (prescribed point, data.tangentNorm point (data.gradient function point))
  simpa only [profileHeight, Real.norm_eq_abs,
    abs_of_nonneg (data.tangentNorm_nonneg point (data.gradient function point))] using h

theorem profileFlux_eq_fiber (data : SmoothInitialData M) (scale : ℝ) (hscale : 0 < scale)
    (prescribed function : M → ℝ) (point : M) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    data.profileFlux scale hscale prescribed function point =
      profileSpatialFlux scale hscale prescribed point (data.gradient function point) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  simp only [profileFlux, profileWeight, profileHeight, data.tangentNorm_eq_bundle_norm,
    profileHeight_norm, profileSpatialFlux, scalarFlux, normalizedSlope, fluxWeight, heightDenominator]

end

end JSPPenrose.SmoothInitialData

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology NNReal RealInnerProductSpace
open CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicProfileMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicProfileBorelSpace : BorelSpace M := ⟨rfl⟩

namespace EnergyGenerator

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
  (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ) (hprescribed : Continuous prescribed)

def profileFluxDensity (function test : EnergyGenerator data domain hcompact) : M → ℝ :=
  fun point => data.metric.inner point
    (data.profileFlux scale hscale prescribed (toSmooth data hcompact function) point)
    (data.gradient (toSmooth data hcompact test) point)

include hprescribed in
theorem profileFluxDensity_continuous (function test : EnergyGenerator data domain hcompact) :
    Continuous (profileFluxDensity data hcompact scale hscale prescribed function test) := by
  have hequal : profileFluxDensity data hcompact scale hscale prescribed function test =
      fun point => data.profileWeight scale hscale prescribed (toSmooth data hcompact function) point *
        scalarGradientPairingDensity data (toSmooth data hcompact function) (toSmooth data hcompact test) point := by
    funext point
    simp only [profileFluxDensity, SmoothInitialData.profileFlux, map_smul,
      ContinuousLinearMap.smul_apply, smul_eq_mul, scalarGradientPairingDensity]
  rw [hequal]
  exact (data.profileWeight_continuous scale hscale prescribed _ hprescribed
    (toSmooth data hcompact function).property.1).mul
    (scalarGradientPairingDensity_continuous data _ _ (toSmooth data hcompact function).property.1
      (toSmooth data hcompact test).property.1)

theorem profileFluxDensity_support (function test : EnergyGenerator data domain hcompact) :
    tsupport (profileFluxDensity data hcompact scale hscale prescribed function test) ⊆
      tsupport (toSmooth data hcompact test : M → ℝ) := by
  apply closure_minimal
  · intro point hpoint
    by_contra houtside
    have hgerm : (toSmooth data hcompact test : M → ℝ) =ᶠ[𝓝 point] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp houtside
    have hgradient : data.gradient (toSmooth data hcompact test) point = 0 := by
      letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      rw [data.gradient_eq_of_eventuallyEq hgerm]
      unfold SmoothInitialData.gradient
      simp only [mvfderiv_zero, map_zero]
    exact hpoint (by simp only [profileFluxDensity, hgradient, map_zero])
  · exact isClosed_tsupport _

include hprescribed in
theorem profileFluxDensity_integrable (function test : EnergyGenerator data domain hcompact) :
    Integrable (profileFluxDensity data hcompact scale hscale prescribed function test) data.volume := by
  letI : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  exact (profileFluxDensity_continuous data hcompact scale hscale prescribed hprescribed function test)
    |>.integrable_of_hasCompactSupport
      ((generator_compact_support hcompact (toSmooth data hcompact test)).of_isClosed_subset
        (isClosed_tsupport _) (profileFluxDensity_support data hcompact scale hscale prescribed function test))

def profileFluxPairing (function test : EnergyGenerator data domain hcompact) : ℝ :=
  ∫ point, profileFluxDensity data hcompact scale hscale prescribed function test point ∂data.volume

theorem profileFluxPairing_zero (test : EnergyGenerator data domain hcompact) :
    profileFluxPairing data hcompact scale hscale prescribed 0 test = 0 := by
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun point => by
    have hzero : data.gradient (toSmooth data hcompact (0 : EnergyGenerator data domain hcompact)) point = 0 := by
      letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      unfold SmoothInitialData.gradient
      simp only [toSmooth, ZeroMemClass.coe_zero, mvfderiv_zero, map_zero]
    simp only [profileFluxDensity, SmoothInitialData.profileFlux, hzero, smul_zero, map_zero, zero_apply,Pi.zero_apply]

include hprescribed in
theorem profileFluxPairing_sub_bound (first second test : EnergyGenerator data domain hcompact) :
    |profileFluxPairing data hcompact scale hscale prescribed first test -
      profileFluxPairing data hcompact scale hscale prescribed second test| ≤
      Real.exp 1 * ‖first - second‖ * ‖test‖ := by
  have hproduct : Integrable (fun point => gradientSize data hcompact (first - second) point *
      gradientSize data hcompact test point) data.volume :=
    (gradientSize_memLp data hcompact (first - second)).integrable_mul (gradientSize_memLp data hcompact test)
  have hpointwise (point : M) :
      |profileFluxDensity data hcompact scale hscale prescribed first test point -
        profileFluxDensity data hcompact scale hscale prescribed second test point| ≤
        Real.exp 1 * (gradientSize data hcompact (first - second) point * gradientSize data hcompact test point) := by
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    have hgradient := data.gradient_sub (toSmooth data hcompact first) (toSmooth data hcompact second)
      (toSmooth data hcompact first).property.1 (toSmooth data hcompact second).property.1 point
    have hflux := (profileSpatialFlux_lipschitz scale hscale prescribed point).norm_sub_le
      (data.gradient (toSmooth data hcompact first) point) (data.gradient (toSmooth data hcompact second) point)
    unfold profileFluxDensity
    change |inner ℝ (data.profileFlux scale hscale prescribed (toSmooth data hcompact first) point)
        (data.gradient (toSmooth data hcompact test) point) -
      inner ℝ (data.profileFlux scale hscale prescribed (toSmooth data hcompact second) point)
        (data.gradient (toSmooth data hcompact test) point)| ≤ _
    rw [← inner_sub_left, data.profileFlux_eq_fiber, data.profileFlux_eq_fiber]
    calc
      _ ≤ ‖profileSpatialFlux scale hscale prescribed point (data.gradient (toSmooth data hcompact first) point) -
          profileSpatialFlux scale hscale prescribed point (data.gradient (toSmooth data hcompact second) point)‖ *
            ‖data.gradient (toSmooth data hcompact test) point‖ := abs_real_inner_le_norm _ _
      _ ≤ (Real.exp 1 * ‖data.gradient (toSmooth data hcompact first) point -
          data.gradient (toSmooth data hcompact second) point‖) *
            ‖data.gradient (toSmooth data hcompact test) point‖ :=
        mul_le_mul_of_nonneg_right hflux (norm_nonneg _)
      _ = _ := by
        rw [← hgradient]
        simp only [gradientSize, data.tangentNorm_eq_bundle_norm, mul_assoc]
        rfl
  have hintegral : (∫ point, gradientSize data hcompact (first - second) point *
      gradientSize data hcompact test point ∂data.volume) ≤ ‖first - second‖ * ‖test‖ := by
    rw [← show inner ℝ (gradientSizeLp data hcompact (first - second)) (gradientSizeLp data hcompact test) =
      ∫ point, gradientSize data hcompact (first - second) point * gradientSize data hcompact test point
        ∂data.volume by
      simpa only [gradientSizeLp, Real.inner_apply] using EllipticPdes.H1Graph.inner_toLp_toLp
        (gradientSize_memLp data hcompact (first - second)) (gradientSize_memLp data hcompact test)]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul (gradientSizeLp_norm_le data hcompact (first - second))
        (gradientSizeLp_norm_le data hcompact test) (norm_nonneg _) (norm_nonneg _))
  rw [profileFluxPairing, profileFluxPairing, ← integral_sub
    (profileFluxDensity_integrable data hcompact scale hscale prescribed hprescribed first test)
    (profileFluxDensity_integrable data hcompact scale hscale prescribed hprescribed second test)]
  have hbound := norm_integral_le_of_norm_le
    (f:=fun point => profileFluxDensity data hcompact scale hscale prescribed first test point -
      profileFluxDensity data hcompact scale hscale prescribed second test point)
    (hproduct.const_mul (Real.exp 1)) (Eventually.of_forall (fun p => by simpa only [Real.norm_eq_abs] using hpointwise p))
  rw [integral_const_mul] at hbound
  simpa only [Real.norm_eq_abs, mul_assoc] using hbound.trans
    (mul_le_mul_of_nonneg_left hintegral (Real.exp_pos 1).le)

private theorem gradient_add (first second : EnergyGenerator data domain hcompact) (point : M) :
    data.gradient (toSmooth data hcompact (first + second)) point =
      data.gradient (toSmooth data hcompact first) point + data.gradient (toSmooth data hcompact second) point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  change data.gradient ((toSmooth data hcompact first : M → ℝ) +
    (toSmooth data hcompact second : M → ℝ)) point = _
  unfold SmoothInitialData.gradient
  rw [mvfderiv_add ((toSmooth data hcompact first).property.1.mdifferentiableAt (by simp))
    ((toSmooth data hcompact second).property.1.mdifferentiableAt (by simp)), map_add]

private theorem gradient_smul (scalar : ℝ) (function : EnergyGenerator data domain hcompact) (point : M) :
    data.gradient (toSmooth data hcompact (scalar • function)) point =
      scalar • data.gradient (toSmooth data hcompact function) point := by
  change data.gradient (fun other => scalar * (toSmooth data hcompact function : M → ℝ) other) point = _
  simpa only [zero_add] using data.gradient_affine
    ((toSmooth data hcompact function).property.1.mdifferentiableAt (by simp)) 0 scalar

def profileFluxFunctionalLinear (function : EnergyGenerator data domain hcompact) :
    EnergyGenerator data domain hcompact →ₗ[ℝ] ℝ where
  toFun := profileFluxPairing data hcompact scale hscale prescribed function
  map_add' first second := by
    have hequal : profileFluxDensity data hcompact scale hscale prescribed function (first + second) =
        profileFluxDensity data hcompact scale hscale prescribed function first +
          profileFluxDensity data hcompact scale hscale prescribed function second := by
      funext point
      simp only [profileFluxDensity, gradient_add, map_add, Pi.add_apply]
    simp only [profileFluxPairing, hequal, Pi.add_apply, integral_add
      (profileFluxDensity_integrable data hcompact scale hscale prescribed hprescribed function first)
      (profileFluxDensity_integrable data hcompact scale hscale prescribed hprescribed function second)]
  map_smul' scalar test := by
    have hequal : profileFluxDensity data hcompact scale hscale prescribed function (scalar • test) =
        fun point => scalar * profileFluxDensity data hcompact scale hscale prescribed function test point := by
      funext point
      simp only [profileFluxDensity, gradient_smul, map_smul, smul_eq_mul]
    simp only [profileFluxPairing, hequal, integral_const_mul, smul_eq_mul,RingHom.id_apply]

def profileFluxFunctional (function : EnergyGenerator data domain hcompact) :
    EnergyGenerator data domain hcompact →L[ℝ] ℝ :=
  (profileFluxFunctionalLinear data hcompact scale hscale prescribed hprescribed function).mkContinuous
    (Real.exp 1 * ‖function‖) (by
      intro test
      have h := profileFluxPairing_sub_bound data hcompact scale hscale prescribed hprescribed function 0 test
      simpa only [profileFluxPairing_zero, sub_zero, Real.norm_eq_abs, profileFluxFunctionalLinear,
        LinearMap.coe_mk, AddHom.coe_mk] using h)

def profileFluxExtendedFunctional (function : EnergyGenerator data domain hcompact) :
    IntrinsicH1 data domain hcompact →L[ℝ] ℝ :=
  (profileFluxFunctional data hcompact scale hscale prescribed hprescribed function).fromCompletion

theorem profileFluxFunctional_apply (function test : EnergyGenerator data domain hcompact) :
    profileFluxFunctional data hcompact scale hscale prescribed hprescribed function test =
      profileFluxPairing data hcompact scale hscale prescribed function test := rfl

theorem profileFluxExtendedFunctional_coe (function test : EnergyGenerator data domain hcompact) :
    profileFluxExtendedFunctional data hcompact scale hscale prescribed hprescribed function test =
      profileFluxPairing data hcompact scale hscale prescribed function test := by
  simpa only [profileFluxExtendedFunctional,profileFluxFunctional_apply] using
    ContinuousLinearMap.fromCompletion_apply_coe
      (profileFluxFunctional data hcompact scale hscale prescribed hprescribed function) test

theorem profileFluxExtendedFunctional_lipschitz :
    LipschitzWith ⟨Real.exp 1, (Real.exp_pos 1).le⟩
      (profileFluxExtendedFunctional data hcompact scale hscale prescribed hprescribed) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro first second
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro test
  refine UniformSpace.Completion.induction_on test ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro generator
    simp only [sub_apply, profileFluxExtendedFunctional_coe, Real.norm_eq_abs,
      UniformSpace.Completion.norm_coe]
    convert! profileFluxPairing_sub_bound data hcompact scale hscale prescribed
      hprescribed first second generator using 1 <;> rfl

theorem profileFluxExtendedFunctional_monotone (first second : EnergyGenerator data domain hcompact) :
    0 ≤ (profileFluxExtendedFunctional data hcompact scale hscale prescribed hprescribed first -
      profileFluxExtendedFunctional data hcompact scale hscale prescribed hprescribed second)
        ((first : IntrinsicH1 data domain hcompact) - second) := by
  rw [← UniformSpace.Completion.coe_sub, ContinuousLinearMap.sub_apply,
    profileFluxExtendedFunctional_coe, profileFluxExtendedFunctional_coe]
  unfold profileFluxPairing
  rw [← integral_sub
    (profileFluxDensity_integrable data hcompact scale hscale prescribed hprescribed first (first - second))
    (profileFluxDensity_integrable data hcompact scale hscale prescribed hprescribed second (first - second))]
  apply integral_nonneg
  intro point
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hgradient := data.gradient_sub (toSmooth data hcompact first) (toSmooth data hcompact second)
    (toSmooth data hcompact first).property.1 (toSmooth data hcompact second).property.1 point
  change 0 ≤ inner ℝ (data.profileFlux scale hscale prescribed (toSmooth data hcompact first) point)
      (data.gradient (toSmooth data hcompact (first - second)) point) -
    inner ℝ (data.profileFlux scale hscale prescribed (toSmooth data hcompact second) point)
      (data.gradient (toSmooth data hcompact (first - second)) point)
  change data.gradient (toSmooth data hcompact (first - second)) point = _ at hgradient
  rw [← inner_sub_left, hgradient, data.profileFlux_eq_fiber, data.profileFlux_eq_fiber]
  exact profileSpatialFlux_monotone scale hscale prescribed point _ _

end EnergyGenerator

namespace IntrinsicH1

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
  (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ) (hprescribed : Continuous prescribed)

def profileFluxFunctional : IntrinsicH1 data domain hcompact →
    (IntrinsicH1 data domain hcompact →L[ℝ] ℝ) :=
  UniformSpace.Completion.extension
    (EnergyGenerator.profileFluxExtendedFunctional data hcompact scale hscale prescribed hprescribed)

theorem profileFluxFunctional_lipschitz :
    LipschitzWith ⟨Real.exp 1, (Real.exp_pos 1).le⟩
      (profileFluxFunctional data hcompact scale hscale prescribed hprescribed) :=
  (EnergyGenerator.profileFluxExtendedFunctional_lipschitz
    data hcompact scale hscale prescribed hprescribed).completion_extension

theorem profileFluxFunctional_coe (function : EnergyGenerator data domain hcompact) :
    profileFluxFunctional data hcompact scale hscale prescribed hprescribed function =
      EnergyGenerator.profileFluxExtendedFunctional data hcompact scale hscale prescribed hprescribed function :=
  UniformSpace.Completion.extension_coe
    (EnergyGenerator.profileFluxExtendedFunctional_lipschitz
      data hcompact scale hscale prescribed hprescribed).uniformContinuous function

theorem profileFluxFunctional_monotone (first second : IntrinsicH1 data domain hcompact) :
    0 ≤ (profileFluxFunctional data hcompact scale hscale prescribed hprescribed first -
      profileFluxFunctional data hcompact scale hscale prescribed hprescribed second) (first - second) := by
  refine UniformSpace.Completion.induction_on first ?_ ?_
  · exact isClosed_le continuous_const
      (((profileFluxFunctional_lipschitz data hcompact scale hscale prescribed hprescribed).continuous.sub
        continuous_const).clm_apply (continuous_id.sub continuous_const))
  · intro firstGenerator
    refine UniformSpace.Completion.induction_on second ?_ ?_
    · exact isClosed_le continuous_const
        ((continuous_const.sub (profileFluxFunctional_lipschitz data hcompact scale hscale prescribed
          hprescribed).continuous).clm_apply (continuous_const.sub continuous_id))
    · intro secondGenerator
      simpa only [profileFluxFunctional_coe] using
        EnergyGenerator.profileFluxExtendedFunctional_monotone data hcompact scale hscale prescribed
          hprescribed firstGenerator secondGenerator

theorem profileFluxFunctional_zero : profileFluxFunctional data hcompact scale hscale prescribed hprescribed 0 = 0 := by
  change profileFluxFunctional data hcompact scale hscale prescribed hprescribed
    ((0 : EnergyGenerator data domain hcompact) : IntrinsicH1 data domain hcompact) = 0
  rw [profileFluxFunctional_coe]
  apply ContinuousLinearMap.ext
  intro test
  refine UniformSpace.Completion.induction_on test ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro generator
    simpa only [ContinuousLinearMap.zero_apply, EnergyGenerator.profileFluxExtendedFunctional_coe] using
      EnergyGenerator.profileFluxPairing_zero data hcompact scale hscale prescribed generator

end IntrinsicH1

end

end JSPPenrose.ManifoldMixedGraph
