module

public import JSPPenrose.IntrinsicScalarSource

/-!
The intrinsic source differs from its positively homogeneous part by a
fixed L2 quantity determined by the lift, regularizer and forcing. This
bound passes to the completed intrinsic H1 space and yields the inverse
normalization-size error used in the compact-resolvent argument.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicNormalizationMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicNormalizationBorelSpace : BorelSpace M := ⟨rfl⟩

def sourceErrorDensity (data : SmoothInitialData M)
    (drift regularizer forcing lift : M → ℝ) (point : M) : ℝ :=
  |drift point| *
      (data.tangentNorm point (data.gradient lift point) + |regularizer point|) +
    |forcing point|

theorem sourceErrorDensity_nonneg (data : SmoothInitialData M)
    (drift regularizer forcing lift : M → ℝ) (point : M) :
    0 ≤ sourceErrorDensity data drift regularizer forcing lift point :=
  add_nonneg (mul_nonneg (abs_nonneg _)
    (add_nonneg (data.tangentNorm_nonneg _ _) (abs_nonneg _))) (abs_nonneg _)

theorem sourceErrorDensity_continuous (data : SmoothInitialData M)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift) :
    Continuous (sourceErrorDensity data drift regularizer forcing lift) :=
  (hdrift.abs.mul ((data.gradientNorm_continuous lift hlift).add hregularizer.abs)).add hforcing.abs

def sourceErrorLp (data : SmoothInitialData M) {domain : Set M}
    (hcompact : IsCompact (closure domain)) (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift) : Lp ℝ 2 data.volume :=
  compactRestrictionLp data (closure domain) hcompact
    (sourceErrorDensity data drift regularizer forcing lift)
    (sourceErrorDensity_continuous data drift regularizer forcing lift
      hdrift hregularizer hforcing hlift)

theorem sourceErrorLp_ae (data : SmoothInitialData M) {domain : Set M}
    (hcompact : IsCompact (closure domain)) (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift) :
    (sourceErrorLp data hcompact drift regularizer forcing lift hdrift hregularizer hforcing hlift : M → ℝ)
      =ᵐ[data.volume]
        (closure domain).indicator (sourceErrorDensity data drift regularizer forcing lift) :=
  compactRestrictionLp_ae data (closure domain) hcompact _ _

namespace EnergyGenerator

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))

theorem regularizedSourceFunction_homogeneous_error
    (drift regularizer forcing lift : M → ℝ)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (function : EnergyGenerator data domain hcompact) (point : M) :
    |regularizedSourceFunction data hcompact drift regularizer forcing lift function point -
        drift point * gradientSize data hcompact function point| ≤
      sourceErrorDensity data drift regularizer forcing lift point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let scalar : M → ℝ := toSmooth data hcompact function
  have hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar :=
    (toSmooth data hcompact function).property.1
  have hgradient : data.gradient (fun other => scalar other + lift other) point -
      data.gradient scalar point = data.gradient lift point := by
    have h := data.gradient_sub_at (fun other => scalar other + lift other) scalar point
      ((hscalar.add hlift).mdifferentiableAt (by simp))
      (hscalar.mdifferentiableAt (by simp))
    have hfunction : (fun other => (scalar other + lift other) - scalar other) = lift := by
      funext other
      ring
    rw [hfunction] at h
    exact h.symm
  have hzero : data.regularizedLaplacianSource scalar drift (fun _ => 0) (fun _ => 0) point =
      drift point * data.tangentNorm point (data.gradient scalar point) := by
    simp only [SmoothInitialData.regularizedLaplacianSource,
      SmoothInitialData.regularizedGradientNorm, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (data.tangentNorm_nonneg _ _)]
  have h := data.regularizedLaplacianSource_abs_sub_le
    (fun other => scalar other + lift other) scalar drift regularizer (fun _ => 0)
    forcing (fun _ => 0) point
  rw [hgradient, hzero, sub_zero, sub_zero] at h
  exact h

theorem regularizedSource_norm_homogeneous_error
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (function : EnergyGenerator data domain hcompact) :
    ‖regularizedSource data hcompact drift regularizer forcing lift
        hdrift hregularizer hforcing hlift function -
      IntrinsicH1.homogeneousSource data hcompact drift hdrift function‖ ≤
        ‖sourceErrorLp data hcompact drift regularizer forcing lift hdrift hregularizer hforcing hlift‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [regularizedSource_ae data hcompact drift regularizer forcing lift
      hdrift hregularizer hforcing hlift function,
    IntrinsicH1.homogeneousSource_coe_ae data hcompact drift hdrift function,
    Lp.coeFn_sub
      (regularizedSource data hcompact drift regularizer forcing lift
        hdrift hregularizer hforcing hlift function)
      (IntrinsicH1.homogeneousSource data hcompact drift hdrift function),
    sourceErrorLp_ae data hcompact drift regularizer forcing lift hdrift hregularizer hforcing hlift]
      with point hsource hhomogeneous hdifference herror
  simp only [Pi.sub_apply] at hdifference
  rw [hdifference, hsource, hhomogeneous, herror, Real.norm_eq_abs]
  by_cases hpoint : point ∈ closure domain
  · rw [indicator_of_mem hpoint, indicator_of_mem hpoint, indicator_of_mem hpoint,
      Real.norm_eq_abs,
      abs_of_nonneg (sourceErrorDensity_nonneg data drift regularizer forcing lift point)]
    exact regularizedSourceFunction_homogeneous_error data hcompact
      drift regularizer forcing lift hlift function point
  · rw [indicator_of_notMem hpoint, indicator_of_notMem hpoint, indicator_of_notMem hpoint,
      sub_self, abs_zero, norm_zero]

end EnergyGenerator

namespace IntrinsicH1

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))

theorem regularizedSource_norm_homogeneous_error
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (function : IntrinsicH1 data domain hcompact) :
    ‖regularizedSource data hcompact drift regularizer forcing lift
        hdrift hregularizer hforcing hlift function - homogeneousSource data hcompact drift hdrift function‖ ≤
      ‖sourceErrorLp data hcompact drift regularizer forcing lift hdrift hregularizer hforcing hlift‖ := by
  refine UniformSpace.Completion.induction_on function
    (isClosed_le
      (((regularizedSource_continuous data hcompact drift regularizer forcing lift
        hdrift hregularizer hforcing hlift).sub
          (homogeneousSource_continuous data hcompact drift hdrift)).norm)
      continuous_const) ?_
  intro generator
  rw [regularizedSource_coe]
  exact EnergyGenerator.regularizedSource_norm_homogeneous_error data hcompact
    drift regularizer forcing lift hdrift hregularizer hforcing hlift generator

theorem regularizedSource_normalization_error
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (size : ℝ) (hsize : 0 < size) (function : IntrinsicH1 data domain hcompact) :
    ‖size⁻¹ • regularizedSource data hcompact drift regularizer forcing lift
        hdrift hregularizer hforcing hlift (size • function) -
      homogeneousSource data hcompact drift hdrift function‖ ≤
        size⁻¹ * ‖sourceErrorLp data hcompact drift regularizer forcing lift
          hdrift hregularizer hforcing hlift‖ := by
  have hidentity :
      size⁻¹ • regularizedSource data hcompact drift regularizer forcing lift
          hdrift hregularizer hforcing hlift (size • function) -
        homogeneousSource data hcompact drift hdrift function =
      size⁻¹ • (regularizedSource data hcompact drift regularizer forcing lift
        hdrift hregularizer hforcing hlift (size • function) -
          homogeneousSource data hcompact drift hdrift (size • function)) := by
    rw [smul_sub, homogeneousSource_nonnegative_smul data hcompact drift hdrift size hsize.le,
      smul_smul, inv_mul_cancel₀ hsize.ne', one_smul]
  rw [hidentity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsize)]
  exact mul_le_mul_of_nonneg_left
    (regularizedSource_norm_homogeneous_error data hcompact drift regularizer forcing lift
      hdrift hregularizer hforcing hlift (size • function)) (inv_nonneg.mpr hsize.le)

theorem exists_regularizedSource_linear_growth
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift) :
    ∃ bound : ℝ≥0, ∀ function : IntrinsicH1 data domain hcompact,
      ‖regularizedSource data hcompact drift regularizer forcing lift
        hdrift hregularizer hforcing hlift function‖ ≤
        (bound : ℝ) * ‖function‖ +
          ‖sourceErrorLp data hcompact drift regularizer forcing lift hdrift hregularizer hforcing hlift‖ := by
  obtain ⟨bound, hbound⟩ := homogeneousSource_norm_bound data hcompact drift hdrift
  refine ⟨bound, fun function => ?_⟩
  have herror := regularizedSource_norm_homogeneous_error data hcompact drift regularizer forcing lift
    hdrift hregularizer hforcing hlift function
  calc
    _ ≤ ‖regularizedSource data hcompact drift regularizer forcing lift
          hdrift hregularizer hforcing hlift function - homogeneousSource data hcompact drift hdrift function‖ +
        ‖homogeneousSource data hcompact drift hdrift function‖ := norm_le_norm_sub_add _ _
    _ ≤ ‖sourceErrorLp data hcompact drift regularizer forcing lift hdrift hregularizer hforcing hlift‖ +
        (bound : ℝ) * ‖function‖ := add_le_add herror (hbound function)
    _ = _ := add_comm _ _

end IntrinsicH1

end

end JSPPenrose.ManifoldMixedGraph
