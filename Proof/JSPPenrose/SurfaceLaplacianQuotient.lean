module

public import JSPPenrose.SurfaceScalarCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
The product and quotient rules for the actual induced surface Laplacian.
The quotient identity is stated through the gradient of the reciprocal.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem surfaceDivergence_add (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {first second : SurfaceVectorField S} {point : S}
    (hfirst : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun other => TotalSpace.mk' SurfacePoint other (first other)) point)
    (hsecond : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun other => TotalSpace.mk' SurfacePoint other (second other)) point) :
    surface.surfaceDivergence data (first + second) point =
      surface.surfaceDivergence data first point + surface.surfaceDivergence data second point := by
  unfold surfaceDivergence
  rw [(surface.surfaceConnection data).isCovariantDerivativeOnUniv.add hfirst hsecond]
  change LinearMap.trace ℝ (SurfaceTangent point)
    ((surface.surfaceConnection data first point).toLinearMap +
      (surface.surfaceConnection data second point).toLinearMap) = _
  exact map_add _ _ _

theorem surfaceLaplacian_product (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {first second : S → ℝ} {point : S}
    (hfirst : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ first point)
    (hsecond : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ second point) :
    surface.surfaceLaplacian data (first * second) point =
      first point * surface.surfaceLaplacian data second point +
        second point * surface.surfaceLaplacian data first point +
        2 * surface.inducedMetric data point (surface.surfaceGradient data first point)
          (surface.surfaceGradient data second point) := by
  have hgradient : surface.surfaceGradient data (first * second) =ᶠ[𝓝 point]
      first • surface.surfaceGradient data second + second • surface.surfaceGradient data first := by
    have hfirstNear := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
      (hfirst.of_le (by simp))
    have hsecondNear := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
      (hsecond.of_le (by simp))
    filter_upwards [hfirstNear, hsecondNear] with other hf hg
    exact surface.surfaceGradient_mul data (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  have hfirstGradient := surface.surfaceGradient_smoothAt data hfirst
  have hsecondGradient := surface.surfaceGradient_smoothAt data hsecond
  have hconnection : surface.surfaceConnection data (surface.surfaceGradient data (first * second)) point =
      surface.surfaceConnection data
        (first • surface.surfaceGradient data second + second • surface.surfaceGradient data first) point := by
    exact (surface.surfaceConnection data).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((surface.surfaceGradient_smoothAt data (hfirst.mul hsecond)).mdifferentiableAt (by simp))
      (((hfirst.smul_section hsecondGradient).add_section
        (hsecond.smul_section hfirstGradient)).mdifferentiableAt (by simp)) (by simp) hgradient
  change surface.surfaceDivergence data (surface.surfaceGradient data (first * second)) point = _
  unfold surfaceDivergence
  rw [hconnection]
  change surface.surfaceDivergence data
    (first • surface.surfaceGradient data second + second • surface.surfaceGradient data first) point = _
  rw [surface.surfaceDivergence_add data
    ((hfirst.smul_section hsecondGradient).mdifferentiableAt (by simp))
    ((hsecond.smul_section hfirstGradient).mdifferentiableAt (by simp)),
    surface.surfaceDivergence_mul_gradient data (hfirst.mdifferentiableAt (by simp)) hsecond,
    surface.surfaceDivergence_mul_gradient data (hsecond.mdifferentiableAt (by simp)) hfirst]
  rw [surface.inducedMetric_symmetric data point
    (surface.surfaceGradient data second point) (surface.surfaceGradient data first point)]
  ring

theorem surfaceGradient_inverse (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {function : S → ℝ} {point : S}
    (hfunction : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) function point)
    (hnonzero : function point ≠ 0) :
    surface.surfaceGradient data (fun other => (function other)⁻¹) point =
      (-(function point ^ 2)⁻¹) • surface.surfaceGradient data function point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro vector
  change surface.inducedMetric data point
      (surface.surfaceGradient data (fun other => (function other)⁻¹) point) vector = _
  rw [surface.surfaceGradient_pairing]
  change mvfderiv (I := 𝓡 2) (fun other => (function other)⁻¹) point vector =
    inner ℝ ((-(function point ^ 2)⁻¹) • surface.surfaceGradient data function point) vector
  rw [real_inner_smul_left]
  change mvfderiv (I := 𝓡 2) (fun other => (function other)⁻¹) point vector =
    (-(function point ^ 2)⁻¹) *
      surface.inducedMetric data point (surface.surfaceGradient data function point) vector
  rw [surface.surfaceGradient_pairing]
  have hinverse : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun scalar : ℝ => scalar⁻¹) (function point) :=
    (hasFDerivAt_inv hnonzero).differentiableAt.mdifferentiableAt
  have hchain := mvfderiv_comp_apply point hinverse hfunction vector
  change mvfderiv (I := 𝓡 2) (fun other => (function other)⁻¹) point vector = _ at hchain
  rw [hchain, mvfderiv_eq_fderiv]
  change fderiv ℝ (fun scalar : ℝ => scalar⁻¹) (function point)
    (mvfderiv (I := 𝓡 2) function point vector) = _
  rw [(hasFDerivAt_inv hnonzero).fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

theorem surfaceLaplacian_inverse (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {function : S → ℝ} {point : S}
    (hfunction : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ function point)
    (hnonzero : function point ≠ 0) :
    surface.surfaceLaplacian data (fun other => (function other)⁻¹) point =
      -(function point ^ 2)⁻¹ * surface.surfaceLaplacian data function point +
        2 * (function point ^ 3)⁻¹ * surface.inducedMetric data point
          (surface.surfaceGradient data function point) (surface.surfaceGradient data function point) := by
  let inverse : S → ℝ := fun other => (function other)⁻¹
  have hinverse := hfunction.inv₀ hnonzero
  have hnonzeroNear := hfunction.continuousAt.eventually_ne hnonzero
  have hproduct : function * inverse =ᶠ[𝓝 point] (fun _ => (1 : ℝ)) := by
    filter_upwards [hnonzeroNear] with other hother
    exact mul_inv_cancel₀ hother
  have hgradientNear : surface.surfaceGradient data (function * inverse) =ᶠ[𝓝 point]
      (fun _ => 0) := by
    filter_upwards [hproduct.eventuallyEq_nhds] with other hother
    apply (surface.surfaceGradient_eq_zero_iff data _ other).mpr
    change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (function * inverse) other = 0
    rw [hother.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  have hconnection : surface.surfaceConnection data (surface.surfaceGradient data (function * inverse)) point = 0 := by
    have h := (surface.surfaceConnection data).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((surface.surfaceGradient_smoothAt data (hfunction.mul hinverse)).mdifferentiableAt (by simp))
      (mdifferentiableAt_zeroSection ..) (by simp) hgradientNear
    have hzero : surface.surfaceConnection data (0 : SurfaceVectorField S) point = 0 :=
      congrArg
        (fun field : ∀ other : S, SurfaceTangent other →L[ℝ] SurfaceTangent other => field point)
        (surface.surfaceConnection data).zero
    exact h.trans hzero
  have hlaplacian : surface.surfaceLaplacian data (function * inverse) point = 0 := by
    change LinearMap.trace ℝ (SurfaceTangent point)
      (surface.surfaceConnection data (surface.surfaceGradient data (function * inverse)) point).toLinearMap = 0
    rw [hconnection]
    exact map_zero _
  have hproductLaplacian := surface.surfaceLaplacian_product data hfunction hinverse
  rw [hlaplacian, surface.surfaceGradient_inverse data
    (hfunction.mdifferentiableAt (by simp)) hnonzero] at hproductLaplacian
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, inverse] at hproductLaplacian
  apply mul_left_cancel₀ hnonzero
  calc
    function point * surface.surfaceLaplacian data inverse point =
        -((function point)⁻¹ * surface.surfaceLaplacian data function point) +
          2 * (function point ^ 2)⁻¹ * surface.inducedMetric data point
            (surface.surfaceGradient data function point) (surface.surfaceGradient data function point) := by
      linarith [hproductLaplacian]
    _ = _ := by field_simp [hnonzero]

theorem surfaceLaplacian_quotient (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {numerator denominator : S → ℝ} {point : S}
    (hnumerator : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ numerator point)
    (hdenominator : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ denominator point)
    (hnonzero : denominator point ≠ 0) :
    surface.surfaceLaplacian data (fun other => numerator other / denominator other) point =
      surface.surfaceLaplacian data numerator point / denominator point -
        numerator point * surface.surfaceLaplacian data denominator point / denominator point ^ 2 -
        2 * surface.inducedMetric data point
          (surface.surfaceGradient data numerator point) (surface.surfaceGradient data denominator point) /
          denominator point ^ 2 +
        2 * numerator point * surface.inducedMetric data point
          (surface.surfaceGradient data denominator point) (surface.surfaceGradient data denominator point) /
          denominator point ^ 3 := by
  have hproduct := surface.surfaceLaplacian_product data hnumerator (hdenominator.inv₀ hnonzero)
  have hequal : (fun other => numerator other / denominator other) =
      numerator * (fun other => (denominator other)⁻¹) := by
    funext other
    exact div_eq_mul_inv _ _
  rw [hequal, hproduct, surface.surfaceLaplacian_inverse data hdenominator hnonzero,
    surface.surfaceGradient_inverse data (hdenominator.mdifferentiableAt (by simp)) hnonzero]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.mul_apply]
  field_simp [hnonzero]
  ring

end

end JSPPenrose.EmbeddedSurface
