import JSPPenrose.SurfaceGradientMagnitude
import JSPPenrose.WeightedScalarComposition
import Mathlib.Analysis.Calculus.MeanValue

/-!
Smooth scalar composition on the actual surface energy generators,
including the fixed-gradient estimate for the completion extension.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace ENNReal NNReal

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance stabilityGeneratorCompositionInstance0 : MeasurableSpace M := borel M
local instance stabilityGeneratorCompositionInstance1 : BorelSpace M := ⟨rfl⟩
local instance stabilityGeneratorCompositionInstance2 : MeasurableSpace S := borel S
local instance stabilityGeneratorCompositionInstance3 : BorelSpace S := ⟨rfl⟩

omit [T2Space M] [T2Space S] [CompactSpace S] in
theorem EmbeddedSurface.surfaceGradient_smooth_scalar_comp (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {scalar : ℝ → ℝ} (hscalar : ContDiff ℝ ∞ scalar)
    {function : S → ℝ} (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function) (point : S) :
    surface.surfaceGradient data (scalar ∘ function) point =
      deriv scalar (function point) • surface.surfaceGradient data function point := by
  have hderivative : mvfderiv (I := 𝓡 2) (scalar ∘ function) point =
      deriv scalar (function point) • mvfderiv (I := 𝓡 2) function point := by
    ext vector
    have hchain := mvfderiv_comp_apply point
      (hscalar.contMDiff.mdifferentiableAt (by simp)) (hfunction.mdifferentiableAt (by simp)) vector
    rw [mvfderiv_eq_fderiv (f := scalar)] at hchain
    change mvfderiv (I := 𝓡 2) (scalar ∘ function) point vector =
      fderiv ℝ scalar (function point) (mvfderiv (I := 𝓡 2) function point vector) at hchain
    simpa only [fderiv_eq_deriv_mul, smul_apply, smul_eq_mul] using hchain
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  unfold EmbeddedSurface.surfaceGradient
  rw [hderivative, map_smul]

namespace SurfaceEnergy.EnergyGenerator

variable (surface : EmbeddedSurface M S) (data : SmoothInitialData M)

def smoothComposition (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar)
    (_hzero : scalar 0 = 0) (function : EnergyGenerator surface data) : EnergyGenerator surface data :=
  (⟨scalar ∘ (toSmooth surface data function : S → ℝ),
    hscalar.comp_contMDiff (toSmooth surface data function).property⟩ : smoothFunctions S)

omit [T2Space M] [T2Space S] [CompactSpace S] in
theorem smoothComposition_gradient (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar)
    (hzero : scalar 0 = 0) (function : EnergyGenerator surface data) (point : S) :
    surface.surfaceGradient data (toSmooth surface data
      (smoothComposition surface data scalar hscalar hzero function)) point =
      deriv scalar ((toSmooth surface data function : S → ℝ) point) •
        surface.surfaceGradient data (toSmooth surface data function) point :=
  surface.surfaceGradient_smooth_scalar_comp data hscalar (toSmooth surface data function).property point

theorem smoothComposition_gradientSize (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar)
    (hzero : scalar 0 = 0) (function : EnergyGenerator surface data) (point : S) :
    gradientSize surface data (smoothComposition surface data scalar hscalar hzero function) point =
      |deriv scalar ((toSmooth surface data function : S → ℝ) point)| * gradientSize surface data function point := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  rw [gradientSize_eq_norm, smoothComposition_gradient, norm_smul, Real.norm_eq_abs,
    ← gradientSize_eq_norm]

omit [T2Space M] [T2Space S] [CompactSpace S] in
theorem smoothComposition_value_sub_le (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar)
    (hzero : scalar 0 = 0) (bound : ℝ) (hbound : ∀ value, |deriv scalar value| ≤ bound)
    (first second : EnergyGenerator surface data) (point : S) :
    |(toSmooth surface data (smoothComposition surface data scalar hscalar hzero first) : S → ℝ) point -
      (toSmooth surface data (smoothComposition surface data scalar hscalar hzero second) : S → ℝ) point| ≤
      bound * |(toSmooth surface data first : S → ℝ) point - (toSmooth surface data second : S → ℝ) point| := by
  have hmean := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun value _ => hscalar.differentiable (by simp) value)
    (fun value _ => by simpa only [Real.norm_eq_abs] using hbound value)
    (mem_univ ((toSmooth surface data second : S → ℝ) point))
    (mem_univ ((toSmooth surface data first : S → ℝ) point))
  simpa only [Real.norm_eq_abs, smoothComposition, toSmooth, Function.comp_apply] using hmean

theorem smoothComposition_density_le (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar)
    (hzero : scalar 0 = 0) (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value, |deriv scalar value| ≤ bound) (function : EnergyGenerator surface data)
    (point : S) :
    energyDensity surface data (toSmooth surface data (smoothComposition surface data scalar hscalar hzero function))
      (toSmooth surface data (smoothComposition surface data scalar hscalar hzero function)) point ≤
      bound ^ 2 * energyDensity surface data (toSmooth surface data function) (toSmooth surface data function) point := by
  have hvalue : |scalar ((toSmooth surface data function : S → ℝ) point)| ≤
      bound * |(toSmooth surface data function : S → ℝ) point| := by
    have hmean := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun value _ => hscalar.differentiable (by simp) value)
      (fun value _ => by simpa only [Real.norm_eq_abs] using hbound value)
      (mem_univ (0 : ℝ)) (mem_univ ((toSmooth surface data function : S → ℝ) point))
    simpa only [hzero, sub_zero, Real.norm_eq_abs] using hmean
  have hvalueSquare := (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg hboundNonnegative (abs_nonneg _))).mpr hvalue
  have hgradient : gradientSize surface data (smoothComposition surface data scalar hscalar hzero function) point ≤
      bound * gradientSize surface data function point := by
    rw [smoothComposition_gradientSize]
    exact mul_le_mul_of_nonneg_right (hbound _) (gradientSize_nonneg surface data function point)
  have hgradientSquare := (sq_le_sq₀ (gradientSize_nonneg surface data _ point)
    (mul_nonneg hboundNonnegative (gradientSize_nonneg surface data function point))).mpr hgradient
  simp only [mul_pow, sq_abs] at hvalueSquare
  rw [mul_pow, gradientSize_sq, gradientSize_sq] at hgradientSquare
  change scalar ((toSmooth surface data function : S → ℝ) point) *
      scalar ((toSmooth surface data function : S → ℝ) point) +
      gradientPairing surface data (toSmooth surface data (smoothComposition surface data scalar hscalar hzero function))
        (toSmooth surface data (smoothComposition surface data scalar hscalar hzero function)) point ≤ _
  unfold energyDensity
  nlinarith

theorem smoothComposition_norm_le (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar)
    (hzero : scalar 0 = 0) (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value, |deriv scalar value| ≤ bound) (function : EnergyGenerator surface data) :
    ‖smoothComposition surface data scalar hscalar hzero function‖ ≤ bound * ‖function‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hboundNonnegative (norm_nonneg _))).mp
  rw [mul_pow, norm_sq, norm_sq, energyPairing, energyPairing, ← integral_const_mul]
  exact integral_mono
    (energyDensity_integrable surface data _ _)
    ((energyDensity_integrable surface data _ _).const_mul (bound ^ 2))
    (smoothComposition_density_le surface data scalar hscalar hzero bound hboundNonnegative hbound function)

theorem smoothComposition_fixed_anchor_gradient_bound
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hbound : ∀ value, |deriv scalar value| ≤ bound)
    (first second anchor : EnergyGenerator surface data) (point : S) :
    gradientSize surface data
      (smoothComposition surface data scalar hscalar hzero first -
        smoothComposition surface data scalar hscalar hzero second) point ≤
      bound * gradientSize surface data (first - anchor) point +
      bound * gradientSize surface data (second - anchor) point +
      |deriv scalar ((toSmooth surface data first : S → ℝ) point) -
        deriv scalar ((toSmooth surface data second : S → ℝ) point)| * gradientSize surface data anchor point := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let a := deriv scalar ((toSmooth surface data first : S → ℝ) point)
  let b := deriv scalar ((toSmooth surface data second : S → ℝ) point)
  let firstGradient := surface.surfaceGradient data (toSmooth surface data first) point
  let secondGradient := surface.surfaceGradient data (toSmooth surface data second) point
  let anchorGradient := surface.surfaceGradient data (toSmooth surface data anchor) point
  have hsplit : a • firstGradient - b • secondGradient =
      a • (firstGradient - anchorGradient) - b • (secondGradient - anchorGradient) +
        (a - b) • anchorGradient := by
    simp only [smul_sub, sub_smul]
    abel
  rw [gradientSize_sub, smoothComposition_gradient, smoothComposition_gradient]
  change ‖a • firstGradient - b • secondGradient‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ ‖a • (firstGradient - anchorGradient) - b • (secondGradient - anchorGradient)‖ +
        ‖(a - b) • anchorGradient‖ := norm_add_le _ _
    _ ≤ (‖a • (firstGradient - anchorGradient)‖ + ‖b • (secondGradient - anchorGradient)‖) +
        ‖(a - b) • anchorGradient‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ = (|a| * gradientSize surface data (first - anchor) point +
        |b| * gradientSize surface data (second - anchor) point) +
        |a - b| * gradientSize surface data anchor point := by
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, gradientSize_sub, gradientSize_sub, gradientSize_eq_norm]
    _ ≤ _ := add_le_add
      (add_le_add
        (mul_le_mul_of_nonneg_right (hbound _) (gradientSize_nonneg surface data _ point))
        (mul_le_mul_of_nonneg_right (hbound _) (gradientSize_nonneg surface data _ point))) le_rfl

theorem norm_le_value_gradient_sum (function : EnergyGenerator surface data) :
    ‖function‖ ≤ ‖valueLp surface data function‖ + ‖gradientSizeLp surface data function‖ := by
  have h := H1.norm_le_value_gradient_sum surface data (function : H1 surface data)
  simpa only [UniformSpace.Completion.norm_coe, H1.valueMap_coe, H1.gradientMagnitude_coe] using h

end SurfaceEnergy.EnergyGenerator

end

end JSPPenrose
