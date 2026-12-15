module

public import JSPPenrose.JangNormalizedTensor
public import JSPPenrose.IntrinsicGradientMagnitude
public import JSPPenrose.JangFluxRealization

/-!
The tensor graph trace is a bounded Lipschitz L2 source on the actual
intrinsic H1 completion. Its construction keeps the compact base region
and the original second fundamental form fixed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace NNReal

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance viscousSourceMeasurableSpace : MeasurableSpace M := borel M
local instance viscousSourceBorelSpace : BorelSpace M := ⟨rfl⟩

namespace EnergyGenerator

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))

def jangTensorSourceFunction (function : EnergyGenerator data domain hcompact) : M → ℝ :=
  fun point =>
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    Jang.graphTrace (data.secondFundamentalForm point)
      (data.gradient (toSmooth data hcompact function) point)

omit [T2Space M] in
theorem jangTensorSourceFunction_continuous (function : EnergyGenerator data domain hcompact) :
    Continuous (jangTensorSourceFunction data hcompact function) := by
  let scalar := toSmooth data hcompact function
  have hweight := (data.jangWeight_smooth scalar scalar.property.1).continuous
  have htrace : Continuous (data.intrinsicTrace data.secondFundamentalForm) :=
    (show ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.intrinsicTrace data.secondFundamentalForm) from
      fun point => data.intrinsicTrace_smoothAt (data.tensor_smooth.contMDiffAt (x := point))).continuous
  have hpair : Continuous (fun point => data.secondFundamentalForm point
      (data.gradient scalar point) (data.gradient scalar point)) := by
    have hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun point => data.secondFundamentalForm point
        (data.gradient scalar point) (data.gradient scalar point)) := by
      intro point
      exact SmoothInitialData.tensorEvaluation_smoothAt (data.tensor_smooth.contMDiffAt (x := point))
        (data.gradient_smooth (scalar.property.1 point)) (data.gradient_smooth (scalar.property.1 point))
    exact hsmooth.continuous
  have hformula : jangTensorSourceFunction data hcompact function = fun point =>
      data.intrinsicTrace data.secondFundamentalForm point -
        data.secondFundamentalForm point (data.gradient scalar point) (data.gradient scalar point) /
          data.jangWeight scalar point ^ 2 := by
    funext point
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    simp only [jangTensorSourceFunction, Jang.graphTrace, Jang.graphWeight,
      SmoothInitialData.jangWeight, SmoothInitialData.intrinsicTrace, data.tangentNorm_eq_bundle_norm, scalar]
  rw [hformula]
  exact htrace.sub (hpair.div (hweight.pow 2) (fun point => pow_ne_zero _ (data.jangWeight_pos scalar point).ne'))

def jangTensorSource (function : EnergyGenerator data domain hcompact) : Lp ℝ 2 data.volume :=
  compactRestrictionLp data (closure domain) hcompact (jangTensorSourceFunction data hcompact function)
    (jangTensorSourceFunction_continuous data hcompact function)

theorem jangTensorSource_ae (function : EnergyGenerator data domain hcompact) :
    (jangTensorSource data hcompact function : M → ℝ) =ᵐ[data.volume]
      (closure domain).indicator (jangTensorSourceFunction data hcompact function) :=
  compactRestrictionLp_ae data (closure domain) hcompact _ _

theorem jangTensorSource_lipschitz_bound (bound : ℝ) (hbound : 0 ≤ bound)
    (htensor : ∀ point ∈ closure domain, ∀ first second : SpatialTangent point,
      |data.secondFundamentalForm point first second| ≤
        bound * data.tangentNorm point first * data.tangentNorm point second)
    (first second : EnergyGenerator data domain hcompact) :
    ‖jangTensorSource data hcompact first - jangTensorSource data hcompact second‖ ≤
      4 * bound * ‖first - second‖ := by
  have hLp : ‖jangTensorSource data hcompact first - jangTensorSource data hcompact second‖ ≤
      (4 * bound) * ‖gradientSizeLp data hcompact (first - second)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [jangTensorSource_ae data hcompact first, jangTensorSource_ae data hcompact second,
      Lp.coeFn_sub (jangTensorSource data hcompact first) (jangTensorSource data hcompact second),
      gradientSizeLp_ae data hcompact (first - second)] with point hfirst hsecond hsub hgradient
    rw [hsub, Pi.sub_apply, hfirst, hsecond, hgradient, Real.norm_eq_abs]
    by_cases hpoint : point ∈ closure domain
    · rw [indicator_of_mem hpoint, indicator_of_mem hpoint, Real.norm_eq_abs,
        gradientSize, abs_of_nonneg (data.tangentNorm_nonneg _ _)]
      let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      have h := Jang.graphTrace_gradient_lipschitz (data.secondFundamentalForm point) bound hbound
        (fun first second => by simpa only [data.tangentNorm_eq_bundle_norm] using (htensor point hpoint first second))
        (data.gradient (toSmooth data hcompact first) point)
        (data.gradient (toSmooth data hcompact second) point)
      have hdifference : data.gradient (toSmooth data hcompact (first - second)) point =
          data.gradient (toSmooth data hcompact first) point - data.gradient (toSmooth data hcompact second) point :=
        data.gradient_sub _ _ (toSmooth data hcompact first).property.1 (toSmooth data hcompact second).property.1 point
      rw [data.tangentNorm_eq_bundle_norm]
      change |Jang.graphTrace (data.secondFundamentalForm point)
          (data.gradient (toSmooth data hcompact first) point) -
        Jang.graphTrace (data.secondFundamentalForm point)
          (data.gradient (toSmooth data hcompact second) point)| ≤
          4 * bound * ‖data.gradient (toSmooth data hcompact (first - second)) point‖
      rw [hdifference]
      exact h
    · rw [indicator_of_notMem hpoint, indicator_of_notMem hpoint, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (norm_nonneg _)
  exact hLp.trans (mul_le_mul_of_nonneg_left (gradientSizeLp_norm_le data hcompact (first - second))
    (by positivity))

theorem jangTensorSource_lipschitz : ∃ bound : ℝ≥0, LipschitzWith bound (jangTensorSource data hcompact) := by
  obtain ⟨bound, hpositive, htensor⟩ := data.exists_compact_tensor_pair_bound (closure domain) hcompact
  refine ⟨⟨4 * bound, by positivity⟩, LipschitzWith.of_dist_le_mul (fun first second => ?_)⟩
  rw [dist_eq_norm,dist_eq_norm]
  exact jangTensorSource_lipschitz_bound data hcompact bound hpositive.le htensor first second

theorem exists_jangTensorSource_bound : ∃ bound ≥ (0 : ℝ),
    ∀ function : EnergyGenerator data domain hcompact, ‖jangTensorSource data hcompact function‖ ≤ bound := by
  obtain ⟨tensorBound, hpositive, htensor⟩ := data.exists_compact_tensor_pair_bound (closure domain) hcompact
  let majorant := compactRestrictionLp data (closure domain) hcompact (fun _ : M => 4 * tensorBound) continuous_const
  refine ⟨‖majorant‖, norm_nonneg _, fun function => ?_⟩
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [jangTensorSource_ae data hcompact function,
    compactRestrictionLp_ae data (closure domain) hcompact (fun _ : M => 4 * tensorBound) continuous_const]
    with point hsource hmajorant
  rw [hsource, hmajorant]
  by_cases hpoint : point ∈ closure domain
  · rw [indicator_of_mem hpoint, indicator_of_mem hpoint, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 4 * tensorBound)]
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    have hdimension : Module.finrank ℝ (SpatialTangent point) = 3 := by
      change Module.finrank ℝ SpatialPoint = 3
      simp [SpatialPoint]
    have hquadratic (vector : SpatialTangent point) :
        |data.secondFundamentalForm point vector vector| ≤ tensorBound * ‖vector‖ ^ 2 := by
      simpa only [data.tangentNorm_eq_bundle_norm, pow_two, mul_assoc] using
        htensor point hpoint vector vector
    have h := Jang.graphTrace_abs_le (V := SpatialTangent point)
      (data.secondFundamentalForm point) tensorBound hpositive.le hquadratic
      (data.gradient (toSmooth data hcompact function) point)
    norm_num only [hdimension, Nat.cast_ofNat] at h
    change |Jang.graphTrace (data.secondFundamentalForm point)
      (data.gradient (toSmooth data hcompact function) point)| ≤ 4 * tensorBound
    exact h
  · simp only [indicator_of_notMem hpoint, norm_zero, le_refl]

end EnergyGenerator

namespace IntrinsicH1

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))

def jangTensorSource : IntrinsicH1 data domain hcompact → Lp ℝ 2 data.volume :=
  UniformSpace.Completion.extension (EnergyGenerator.jangTensorSource data hcompact)

theorem jangTensorSource_continuous : Continuous (jangTensorSource data hcompact) := by
  obtain ⟨bound, hbound⟩ := EnergyGenerator.jangTensorSource_lipschitz data hcompact
  exact hbound.completion_extension.continuous

theorem jangTensorSource_coe (function : EnergyGenerator data domain hcompact) :
    jangTensorSource data hcompact function = EnergyGenerator.jangTensorSource data hcompact function := by
  obtain ⟨bound, hbound⟩ := EnergyGenerator.jangTensorSource_lipschitz data hcompact
  exact UniformSpace.Completion.extension_coe hbound.uniformContinuous function

theorem exists_jangTensorSource_bound : ∃ bound ≥ (0 : ℝ),
    ∀ function : IntrinsicH1 data domain hcompact, ‖jangTensorSource data hcompact function‖ ≤ bound := by
  obtain ⟨bound, hnonnegative, hbound⟩ := EnergyGenerator.exists_jangTensorSource_bound data hcompact
  refine ⟨bound, hnonnegative, fun function => ?_⟩
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · exact isClosed_le (jangTensorSource_continuous data hcompact).norm continuous_const
  · intro generator
    simpa only [jangTensorSource_coe] using hbound generator

end IntrinsicH1

end

end JSPPenrose.ManifoldMixedGraph
