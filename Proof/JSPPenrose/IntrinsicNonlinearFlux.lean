module

public import JSPPenrose.JangFluxMonotonicity
public import JSPPenrose.JangFluxRealization
public import JSPPenrose.JangPrincipalBound
public import JSPPenrose.IntrinsicGradientMagnitude
public import JSPPenrose.CompletionBilinear
public import EllipticPdes.Form.BilinearForm
public import Mathlib.Topology.MetricSpace.Completion

/-!
The normalized graph gradient defines a Lipschitz map from the actual
intrinsic H1 completion to its continuous dual. Its monotonicity is
inherited from the pointwise graph flux through the dense generators.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance nonlinearFluxMeasurableSpace : MeasurableSpace M := borel M
local instance nonlinearFluxBorelSpace : BorelSpace M := ⟨rfl⟩

namespace EnergyGenerator

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))

def jangFluxDensity (function test : EnergyGenerator data domain hcompact) : M → ℝ :=
  fun point => data.metric.inner point (data.jangFlux (toSmooth data hcompact function) point)
    (data.gradient (toSmooth data hcompact test) point)

theorem jangFluxDensity_continuous (function test : EnergyGenerator data domain hcompact) :
    Continuous (jangFluxDensity data hcompact function test) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (jangFluxDensity data hcompact function test) := by
    intro point
    exact ((data.jangFlux_smooth (toSmooth data hcompact function)
      (toSmooth data hcompact function).property.1) point).inner_bundle
        (data.gradient_smooth ((toSmooth data hcompact test).property.1 point))
  exact hsmooth.continuous

theorem jangFluxDensity_support (function test : EnergyGenerator data domain hcompact) :
    tsupport (jangFluxDensity data hcompact function test) ⊆
      tsupport (toSmooth data hcompact test : M → ℝ) := by
  apply closure_minimal
  · intro point hpoint
    by_contra houtside
    have hgerm : (toSmooth data hcompact test : M → ℝ) =ᶠ[𝓝 point] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp houtside
    have hgradient : data.gradient (toSmooth data hcompact test) point = 0 := by
      let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      rw [data.gradient_eq_of_eventuallyEq hgerm]
      unfold SmoothInitialData.gradient
      simp only [mvfderiv_zero, map_zero]
    exact hpoint (by simp only [jangFluxDensity, hgradient, map_zero])
  · exact isClosed_tsupport _

theorem jangFluxDensity_integrable (function test : EnergyGenerator data domain hcompact) :
    Integrable (jangFluxDensity data hcompact function test) data.volume := by
  letI : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  exact (jangFluxDensity_continuous data hcompact function test).integrable_of_hasCompactSupport
    ((generator_compact_support hcompact (toSmooth data hcompact test)).of_isClosed_subset
      (isClosed_tsupport _) (jangFluxDensity_support data hcompact function test))

def jangFluxPairing (function test : EnergyGenerator data domain hcompact) : ℝ :=
  ∫ point, jangFluxDensity data hcompact function test point ∂data.volume

theorem jangFluxPairing_zero (test : EnergyGenerator data domain hcompact) :
    jangFluxPairing data hcompact 0 test = 0 := by
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun point => by
    have hzero : data.gradient (toSmooth data hcompact (0 : EnergyGenerator data domain hcompact)) point = 0 := by
      let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      unfold SmoothInitialData.gradient
      simp only [toSmooth, ZeroMemClass.coe_zero, mvfderiv_zero, map_zero]
    simp only [jangFluxDensity, SmoothInitialData.jangFlux, hzero, smul_zero, map_zero, zero_apply, Pi.zero_apply]

theorem jangFluxPairing_sub_bound (first second test : EnergyGenerator data domain hcompact) :
    |jangFluxPairing data hcompact first test - jangFluxPairing data hcompact second test| ≤
      2 * ‖first - second‖ * ‖test‖ := by
  have hproduct : Integrable (fun point => gradientSize data hcompact (first - second) point *
      gradientSize data hcompact test point) data.volume :=
    (gradientSize_memLp data hcompact (first - second)).integrable_mul (gradientSize_memLp data hcompact test)
  have hpointwise (point : M) : |jangFluxDensity data hcompact first test point -
      jangFluxDensity data hcompact second test point| ≤
        2 * (gradientSize data hcompact (first - second) point * gradientSize data hcompact test point) := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    have hgradient := data.gradient_sub (toSmooth data hcompact first) (toSmooth data hcompact second)
      (toSmooth data hcompact first).property.1 (toSmooth data hcompact second).property.1 point
    have hflux := Jang.graphFlux_lipschitz.norm_sub_le
      (data.gradient (toSmooth data hcompact first) point) (data.gradient (toSmooth data hcompact second) point)
    have hidentity (function : EnergyGenerator data domain hcompact) :
        data.jangFlux (toSmooth data hcompact function) point =
          Jang.graphFlux (data.gradient (toSmooth data hcompact function) point) := by
      simp only [SmoothInitialData.jangFlux, Jang.graphFlux, Jang.graphWeight,
        SmoothInitialData.jangWeight, data.tangentNorm_eq_bundle_norm]
    unfold jangFluxDensity
    change |inner ℝ (data.jangFlux (toSmooth data hcompact first) point)
        (data.gradient (toSmooth data hcompact test) point) -
      inner ℝ (data.jangFlux (toSmooth data hcompact second) point)
        (data.gradient (toSmooth data hcompact test) point)| ≤ _
    rw [← inner_sub_left, hidentity first, hidentity second]
    calc
      _ ≤ ‖Jang.graphFlux (data.gradient (toSmooth data hcompact first) point) -
          Jang.graphFlux (data.gradient (toSmooth data hcompact second) point)‖ *
            ‖data.gradient (toSmooth data hcompact test) point‖ := abs_real_inner_le_norm _ _
      _ ≤ (2 * ‖data.gradient (toSmooth data hcompact first) point -
          data.gradient (toSmooth data hcompact second) point‖) *
            ‖data.gradient (toSmooth data hcompact test) point‖ :=
        mul_le_mul_of_nonneg_right hflux (norm_nonneg _)
      _ = _ := by
        rw [← hgradient]
        change (2 * ‖data.gradient (toSmooth data hcompact (first - second)) point‖) *
          ‖data.gradient (toSmooth data hcompact test) point‖ = _
        simp only [gradientSize, data.tangentNorm_eq_bundle_norm, mul_assoc]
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
  rw [jangFluxPairing, jangFluxPairing, ← integral_sub
    (jangFluxDensity_integrable data hcompact first test) (jangFluxDensity_integrable data hcompact second test)]
  have hbound := norm_integral_le_of_norm_le (f:=fun x => jangFluxDensity data hcompact first test x -
    jangFluxDensity data hcompact second test x) (hproduct.const_mul 2)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs];exact hpointwise x)
  rw [integral_const_mul] at hbound
  simpa only [Real.norm_eq_abs, mul_assoc] using hbound.trans
    (mul_le_mul_of_nonneg_left hintegral (by norm_num : (0 : ℝ) ≤ 2))

private theorem gradient_add (first second : EnergyGenerator data domain hcompact) (point : M) :
    data.gradient (toSmooth data hcompact (first + second)) point =
      data.gradient (toSmooth data hcompact first) point +
        data.gradient (toSmooth data hcompact second) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  change data.gradient ((toSmooth data hcompact first : M → ℝ) +
    (toSmooth data hcompact second : M → ℝ)) point = _
  unfold SmoothInitialData.gradient
  rw [mvfderiv_add ((toSmooth data hcompact first).property.1.mdifferentiableAt (by simp))
    ((toSmooth data hcompact second).property.1.mdifferentiableAt (by simp)), map_add]

private theorem gradient_smul (scalar : ℝ) (first : EnergyGenerator data domain hcompact) (point : M) :
    data.gradient (toSmooth data hcompact (scalar • first)) point =
      scalar • data.gradient (toSmooth data hcompact first) point := by
  change data.gradient (fun other => scalar * (toSmooth data hcompact first : M → ℝ) other) point = _
  simpa only [zero_add] using data.gradient_affine
    ((toSmooth data hcompact first).property.1.mdifferentiableAt (by simp)) 0 scalar

def jangFluxFunctionalLinear (function : EnergyGenerator data domain hcompact) :
    EnergyGenerator data domain hcompact →ₗ[ℝ] ℝ where
  toFun := jangFluxPairing data hcompact function
  map_add' first second := by
    have hequal : jangFluxDensity data hcompact function (first + second) =
        jangFluxDensity data hcompact function first + jangFluxDensity data hcompact function second := by
      funext point
      simp only [jangFluxDensity, gradient_add, map_add, Pi.add_apply]
    simp only [jangFluxPairing, hequal, Pi.add_apply, integral_add
      (jangFluxDensity_integrable data hcompact function first)
      (jangFluxDensity_integrable data hcompact function second)]
  map_smul' scalar test := by
    have hequal : jangFluxDensity data hcompact function (scalar • test) =
        fun point => scalar * jangFluxDensity data hcompact function test point := by
      funext point
      simp only [jangFluxDensity, gradient_smul, map_smul, smul_eq_mul]
    simp only [jangFluxPairing, hequal, integral_const_mul, smul_eq_mul, RingHom.id_apply]

def jangFluxFunctional (function : EnergyGenerator data domain hcompact) :
    EnergyGenerator data domain hcompact →L[ℝ] ℝ :=
  (jangFluxFunctionalLinear data hcompact function).mkContinuous (2 * ‖function‖) (by
    intro test
    have h := jangFluxPairing_sub_bound data hcompact function 0 test
    simpa only [jangFluxPairing_zero, sub_zero, Real.norm_eq_abs, jangFluxFunctionalLinear,
      LinearMap.coe_mk, AddHom.coe_mk] using h)

theorem jangFluxFunctional_apply (function test : EnergyGenerator data domain hcompact) :
    jangFluxFunctional data hcompact function test = jangFluxPairing data hcompact function test := rfl

def jangFluxExtendedFunctional (function : EnergyGenerator data domain hcompact) :
    IntrinsicH1 data domain hcompact →L[ℝ] ℝ :=
  (jangFluxFunctional data hcompact function).fromCompletion

theorem jangFluxExtendedFunctional_coe (function test : EnergyGenerator data domain hcompact) :
    jangFluxExtendedFunctional data hcompact function test = jangFluxPairing data hcompact function test := by
  simpa only [jangFluxFunctional_apply,jangFluxExtendedFunctional] using
    ContinuousLinearMap.fromCompletion_apply_coe (jangFluxFunctional data hcompact function) test

theorem jangFluxExtendedFunctional_lipschitz :
    LipschitzWith 2 (jangFluxExtendedFunctional data hcompact) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro first second
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro test
  refine UniformSpace.Completion.induction_on test ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro generator
    simpa only [_root_.sub_apply, jangFluxExtendedFunctional_coe,
      Real.norm_eq_abs, UniformSpace.Completion.norm_coe, NNReal.coe_ofNat] using
        jangFluxPairing_sub_bound data hcompact first second generator

theorem jangFluxExtendedFunctional_monotone (first second : EnergyGenerator data domain hcompact) :
    0 ≤ (jangFluxExtendedFunctional data hcompact first -
      jangFluxExtendedFunctional data hcompact second)
        ((first : IntrinsicH1 data domain hcompact) - second) := by
  rw [← UniformSpace.Completion.coe_sub, _root_.sub_apply,
    jangFluxExtendedFunctional_coe, jangFluxExtendedFunctional_coe]
  unfold jangFluxPairing
  rw [← integral_sub (jangFluxDensity_integrable data hcompact first (first - second))
    (jangFluxDensity_integrable data hcompact second (first - second))]
  apply integral_nonneg
  intro point
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hgradient := data.gradient_sub (toSmooth data hcompact first) (toSmooth data hcompact second)
    (toSmooth data hcompact first).property.1 (toSmooth data hcompact second).property.1 point
  change inner ℝ (data.jangFlux (toSmooth data hcompact first) point)
      (data.gradient (toSmooth data hcompact (first - second)) point) -
    inner ℝ (data.jangFlux (toSmooth data hcompact second) point)
      (data.gradient (toSmooth data hcompact (first - second)) point) ≥ 0
  have hgradient' : data.gradient (toSmooth data hcompact (first - second)) point =
      data.gradient (toSmooth data hcompact first) point -
        data.gradient (toSmooth data hcompact second) point := hgradient
  rw [← inner_sub_left, hgradient']
  have h := Jang.graphFlux_monotone (data.gradient (toSmooth data hcompact first) point)
    (data.gradient (toSmooth data hcompact second) point)
  simpa only [SmoothInitialData.jangFlux, Jang.graphFlux, Jang.graphWeight,
    SmoothInitialData.jangWeight, data.tangentNorm_eq_bundle_norm] using h

end EnergyGenerator

namespace IntrinsicH1

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))

def jangFluxFunctional : IntrinsicH1 data domain hcompact →
    (IntrinsicH1 data domain hcompact →L[ℝ] ℝ) :=
  UniformSpace.Completion.extension (EnergyGenerator.jangFluxExtendedFunctional data hcompact)

theorem jangFluxFunctional_lipschitz : LipschitzWith 2 (jangFluxFunctional data hcompact) :=
  (EnergyGenerator.jangFluxExtendedFunctional_lipschitz data hcompact).completion_extension

theorem jangFluxFunctional_coe (function : EnergyGenerator data domain hcompact) :
    jangFluxFunctional data hcompact function = EnergyGenerator.jangFluxExtendedFunctional data hcompact function :=
  UniformSpace.Completion.extension_coe
    (EnergyGenerator.jangFluxExtendedFunctional_lipschitz data hcompact).uniformContinuous function

theorem jangFluxFunctional_monotone (first second : IntrinsicH1 data domain hcompact) :
    0 ≤ (jangFluxFunctional data hcompact first - jangFluxFunctional data hcompact second) (first - second) := by
  refine UniformSpace.Completion.induction_on first ?_ ?_
  · exact isClosed_le continuous_const
      (((jangFluxFunctional_lipschitz data hcompact).continuous.sub continuous_const).clm_apply (continuous_id.sub continuous_const))
  · intro firstGenerator
    refine UniformSpace.Completion.induction_on second ?_ ?_
    · exact isClosed_le continuous_const
        ((continuous_const.sub (jangFluxFunctional_lipschitz data hcompact).continuous).clm_apply (continuous_const.sub continuous_id))
    · intro secondGenerator
      simpa only [jangFluxFunctional_coe] using
        EnergyGenerator.jangFluxExtendedFunctional_monotone data hcompact firstGenerator secondGenerator

theorem jangFluxFunctional_zero : jangFluxFunctional data hcompact 0 = 0 := by
  change jangFluxFunctional data hcompact
    ((0 : EnergyGenerator data domain hcompact) : IntrinsicH1 data domain hcompact) = 0
  rw [jangFluxFunctional_coe]
  apply ContinuousLinearMap.ext
  intro test
  refine UniformSpace.Completion.induction_on test ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro generator
    simpa only [_root_.zero_apply, EnergyGenerator.jangFluxExtendedFunctional_coe] using
      EnergyGenerator.jangFluxPairing_zero data hcompact generator

end IntrinsicH1

end

end JSPPenrose.ManifoldMixedGraph
