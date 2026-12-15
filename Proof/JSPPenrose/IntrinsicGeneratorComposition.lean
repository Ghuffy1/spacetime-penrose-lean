module

public import JSPPenrose.IntrinsicGradientMagnitude
public import JSPPenrose.LocalScalarComparison
public import Mathlib.Analysis.Calculus.MeanValue

/-!
Smooth scalar composition on the actual intrinsic energy generators.
The chain rule uses the metric-dual definition of the gradient. The
fixed-anchor estimate separates two small gradient differences from one
bounded multiplier applied to a fixed smooth gradient. This is the
pointwise estimate needed for a later Cauchy-preserving extension.

The scalar estimates use the mean-value theorem from mathlib. The
completed composition map and truncation construction remain subsequent
steps.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold RealInnerProductSpace

namespace JSPPenrose

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothInitialData

theorem gradient_smooth_scalar_comp (data : SmoothInitialData M)
    {scalar : ℝ → ℝ} (hscalar : ContDiff ℝ ∞ scalar)
    {function : M → ℝ} (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (point : M) :
    data.gradient (scalar ∘ function) point =
      deriv scalar (function point) • data.gradient function point := by
  have hderivative : mvfderiv (I := 𝓡∂ 3) (scalar ∘ function) point =
      deriv scalar (function point) • mvfderiv (I := 𝓡∂ 3) function point := by
    ext vector
    have hchain := mvfderiv_comp_apply point
      (hscalar.contMDiff.mdifferentiableAt (by simp))
      (hfunction.mdifferentiableAt (by simp)) vector
    rw [mvfderiv_eq_fderiv (f := scalar)] at hchain
    change mvfderiv (I := 𝓡∂ 3) (scalar ∘ function) point vector =
      fderiv ℝ scalar (function point) (mvfderiv (I := 𝓡∂ 3) function point vector)
        at hchain
    simpa only [fderiv_eq_deriv_mul, smul_apply, smul_eq_mul]
      using hchain
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  unfold gradient
  rw [hderivative, map_smul]

end SmoothInitialData

namespace ManifoldMixedGraph

local instance generatorCompositionMeasurableSpace : MeasurableSpace M := borel M
local instance generatorCompositionBorelSpace : BorelSpace M := ⟨rfl⟩

variable {domain : Set M}

def smoothScalarComposition (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar)
    (hzero : scalar 0 = 0) (function : smoothGenerators domain) :
    smoothGenerators domain :=
  ⟨scalar ∘ (function : M → ℝ), hscalar.comp_contMDiff function.property.1,
    (tsupport_comp_subset hzero (function : M → ℝ)).trans function.property.2⟩

theorem smoothScalarComposition_support
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (function : smoothGenerators domain) :
    tsupport (smoothScalarComposition scalar hscalar hzero function : M → ℝ) ⊆
      tsupport (function : M → ℝ) :=
  tsupport_comp_subset hzero (function : M → ℝ)

namespace EnergyGenerator

variable (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))

def smoothComposition (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar)
    (hzero : scalar 0 = 0) (function : EnergyGenerator data domain hcompact) :
    EnergyGenerator data domain hcompact :=
  smoothScalarComposition scalar hscalar hzero (toSmooth data hcompact function)

theorem smoothComposition_gradient
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (function : EnergyGenerator data domain hcompact) (point : M) :
    data.gradient (toSmooth data hcompact
      (smoothComposition data hcompact scalar hscalar hzero function)) point =
      deriv scalar ((toSmooth data hcompact function : M → ℝ) point) •
        data.gradient (toSmooth data hcompact function) point := by
  exact data.gradient_smooth_scalar_comp hscalar
    (toSmooth data hcompact function).property.1 point

theorem smoothComposition_gradientSize
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (function : EnergyGenerator data domain hcompact) (point : M) :
    gradientSize data hcompact (smoothComposition data hcompact scalar hscalar hzero function) point =
      |deriv scalar ((toSmooth data hcompact function : M → ℝ) point)| *
        gradientSize data hcompact function point := by
  unfold gradientSize
  rw [smoothComposition_gradient, data.tangentNorm_smul]

theorem smoothComposition_value_sub_le
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (first second : EnergyGenerator data domain hcompact) (point : M) :
    |(toSmooth data hcompact (smoothComposition data hcompact scalar hscalar hzero first) : M → ℝ) point -
        (toSmooth data hcompact (smoothComposition data hcompact scalar hscalar hzero second) : M → ℝ) point| ≤
      bound * |(toSmooth data hcompact first : M → ℝ) point - (toSmooth data hcompact second : M → ℝ) point| := by
  have hmean := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun value _ => hscalar.differentiable (by simp) value)
    (fun value _ => by simpa only [Real.norm_eq_abs] using hbound value)
    (mem_univ ((toSmooth data hcompact second : M → ℝ) point))
    (mem_univ ((toSmooth data hcompact first : M → ℝ) point))
  simpa only [Real.norm_eq_abs, smoothComposition, smoothScalarComposition, toSmooth,
    Function.comp_apply] using hmean

theorem smoothComposition_density_le
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (function : EnergyGenerator data domain hcompact) (point : M) :
    data.scalarH1Density (toSmooth data hcompact
      (smoothComposition data hcompact scalar hscalar hzero function)) point ≤
      bound ^ 2 * data.scalarH1Density (toSmooth data hcompact function) point := by
  have hvalue : |scalar ((toSmooth data hcompact function : M → ℝ) point)| ≤
      bound * |(toSmooth data hcompact function : M → ℝ) point| := by
    have hmean := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun value _ => hscalar.differentiable (by simp) value)
      (fun value _ => by simpa only [Real.norm_eq_abs] using hbound value)
      (mem_univ (0 : ℝ)) (mem_univ ((toSmooth data hcompact function : M → ℝ) point))
    simpa only [hzero, sub_zero, Real.norm_eq_abs] using hmean
  have hvalueSquare := (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg hboundNonnegative (abs_nonneg _))).mpr hvalue
  have hgradient : gradientSize data hcompact
      (smoothComposition data hcompact scalar hscalar hzero function) point ≤
      bound * gradientSize data hcompact function point := by
    rw [smoothComposition_gradientSize]
    exact mul_le_mul_of_nonneg_right (hbound _) (data.tangentNorm_nonneg _ _)
  have hgradientSquare := (sq_le_sq₀ (data.tangentNorm_nonneg _ _)
    (mul_nonneg hboundNonnegative (data.tangentNorm_nonneg _ _))).mpr hgradient
  simp only [mul_pow, sq_abs] at hvalueSquare
  rw [mul_pow] at hgradientSquare
  change (scalar ((toSmooth data hcompact function : M → ℝ) point)) ^ 2 +
      gradientSize data hcompact (smoothComposition data hcompact scalar hscalar hzero function) point ^ 2 ≤
    bound ^ 2 * (((toSmooth data hcompact function : M → ℝ) point) ^ 2 +
      gradientSize data hcompact function point ^ 2)
  exact (add_le_add hvalueSquare hgradientSquare).trans_eq (mul_add _ _ _).symm

theorem smoothComposition_norm_le
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (function : EnergyGenerator data domain hcompact) :
    ‖smoothComposition data hcompact scalar hscalar hzero function‖ ≤ bound * ‖function‖ := by
  let hfirst := toSmooth data hcompact
    (smoothComposition data hcompact scalar hscalar hzero function)
  let hsecond := toSmooth data hcompact function
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hboundNonnegative (norm_nonneg _))).mp
  rw [mul_pow, norm_sq, norm_sq, SmoothInitialData.scalarH1Energy]
  calc
    (∫ point, data.scalarH1Density hfirst point ∂data.volume) ≤
        ∫ point, bound ^ 2 * data.scalarH1Density hsecond point ∂data.volume :=
      integral_mono
        (data.scalarH1Density_integrable hfirst hfirst.property.1
          (generator_compact_support hcompact hfirst))
        ((data.scalarH1Density_integrable hsecond hsecond.property.1
          (generator_compact_support hcompact hsecond)).const_mul (bound ^ 2))
        (smoothComposition_density_le data hcompact scalar hscalar hzero bound
          hboundNonnegative hbound function)
    _ = bound ^ 2 * ∫ point, data.scalarH1Density hsecond point ∂data.volume :=
      integral_const_mul _ _

theorem smoothComposition_fixed_anchor_gradient_bound
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (first second anchor : EnergyGenerator data domain hcompact) (point : M) :
    gradientSize data hcompact
      (smoothComposition data hcompact scalar hscalar hzero first -
        smoothComposition data hcompact scalar hscalar hzero second) point ≤
      bound * gradientSize data hcompact (first - anchor) point +
      bound * gradientSize data hcompact (second - anchor) point +
      |deriv scalar ((toSmooth data hcompact first : M → ℝ) point) -
        deriv scalar ((toSmooth data hcompact second : M → ℝ) point)| *
          gradientSize data hcompact anchor point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let a := deriv scalar ((toSmooth data hcompact first : M → ℝ) point)
  let b := deriv scalar ((toSmooth data hcompact second : M → ℝ) point)
  let firstGradient := data.gradient (toSmooth data hcompact first) point
  let secondGradient := data.gradient (toSmooth data hcompact second) point
  let anchorGradient := data.gradient (toSmooth data hcompact anchor) point
  have hsplit : a • firstGradient - b • secondGradient =
      a • (firstGradient - anchorGradient) - b • (secondGradient - anchorGradient) +
        (a - b) • anchorGradient := by
    simp only [smul_sub, sub_smul]
    abel
  have hgradientSub (u v : EnergyGenerator data domain hcompact) :
      gradientSize data hcompact (u - v) point =
        ‖data.gradient (toSmooth data hcompact u) point -
          data.gradient (toSmooth data hcompact v) point‖ := by
    unfold gradientSize
    change data.tangentNorm point
      (data.gradient (fun x => (toSmooth data hcompact u : M → ℝ) x - (toSmooth data hcompact v : M → ℝ) x) point) = _
    rw [data.gradient_sub_at _ _ point
      ((toSmooth data hcompact u).property.1.mdifferentiableAt (by simp))
      ((toSmooth data hcompact v).property.1.mdifferentiableAt (by simp)),
      data.tangentNorm_eq_bundle_norm]
  rw [hgradientSub, smoothComposition_gradient, smoothComposition_gradient]
  change ‖a • firstGradient - b • secondGradient‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ ‖a • (firstGradient - anchorGradient) - b • (secondGradient - anchorGradient)‖ +
        ‖(a - b) • anchorGradient‖ := norm_add_le _ _
    _ ≤ (‖a • (firstGradient - anchorGradient)‖ + ‖b • (secondGradient - anchorGradient)‖) +
        ‖(a - b) • anchorGradient‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ = (|a| * gradientSize data hcompact (first - anchor) point +
        |b| * gradientSize data hcompact (second - anchor) point) +
        |a - b| * gradientSize data hcompact anchor point := by
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, hgradientSub, hgradientSub]
      rfl
    _ ≤ _ := add_le_add
      (add_le_add
        (mul_le_mul_of_nonneg_right (hbound _) (data.tangentNorm_nonneg _ _))
        (mul_le_mul_of_nonneg_right (hbound _) (data.tangentNorm_nonneg _ _))) le_rfl

end EnergyGenerator

end ManifoldMixedGraph

end JSPPenrose
