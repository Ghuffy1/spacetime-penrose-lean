module

public import JSPPenrose.LocalScalarComparison
public import JSPPenrose.SurfaceSecondFundamentalForm
public import JSPPenrose.SurfaceScalarCalculus
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
The derivative of a normalized gradient under an affine change of its
defining function. The calculation is in the actual metric of a fixed
ambient tangent space.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem hasDerivAt_normalized_affine
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (vector variation : V) (hnonzero : vector ≠ 0) :
    HasDerivAt (fun parameter : ℝ =>
      (‖vector + parameter • variation‖)⁻¹ • (vector + parameter • variation))
      ((‖vector‖)⁻¹ • variation -
        (inner ℝ vector variation / ‖vector‖ ^ 3) • vector) 0 := by
  have hnorm : ‖vector‖ ≠ 0 := norm_ne_zero_iff.mpr hnonzero
  have hpath : HasDerivAt (fun parameter : ℝ => vector + parameter • variation) variation 0 := by
    simpa +instances only [Pi.add_apply, id_eq, zero_add, zero_smul, one_smul] using!
      (hasDerivAt_const (0 : ℝ) vector).add ((hasDerivAt_id (0 : ℝ)).smul_const variation)
  have hsquare : HasDerivAt (fun parameter : ℝ => ‖vector + parameter • variation‖ ^ 2)
      (2 * inner ℝ vector variation) 0 := by
    simpa only [zero_smul, add_zero] using hpath.norm_sq
  have hnormDerivative : HasDerivAt (fun parameter : ℝ => ‖vector + parameter • variation‖)
      (inner ℝ vector variation / ‖vector‖) 0 := by
    have h := hsquare.sqrt (by simpa only [zero_smul, add_zero] using pow_ne_zero 2 hnorm)
    have hcoefficient : (2 * inner ℝ vector variation) / (2 * ‖vector‖) =
        inner ℝ vector variation / ‖vector‖ := by ring
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), zero_smul, add_zero,
      hcoefficient] using h
  have hinverse := hnormDerivative.inv (by simpa only [zero_smul, add_zero] using hnorm)
  have h := hinverse.smul hpath
  have hcoefficient : -(inner ℝ vector variation / ‖vector‖) / ‖vector‖ ^ 2 =
      -(inner ℝ vector variation / ‖vector‖ ^ 3) := by
    field_simp
  simpa +instances only [Pi.inv_apply, Pi.smul_apply, zero_smul, add_zero, hcoefficient,
    neg_smul, sub_eq_add_neg] using! h

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem gradient_sub_smul_at (data : SmoothInitialData M)
    (function perturbation : M → ℝ) (point : M)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point)
    (hperturbation : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) perturbation point)
    (parameter : ℝ) :
    data.gradient (fun other => function other - parameter * perturbation other) point =
      data.gradient function point - parameter • data.gradient perturbation point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  have hscalar : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun other => parameter * perturbation other) point :=
    mdifferentiableAt_const.mul hperturbation
  rw [data.gradient_sub_at function (fun other => parameter * perturbation other) point
    hfunction hscalar]
  congr 1
  have hderivative : mvfderiv (I := 𝓡∂ 3) (fun other => parameter * perturbation other) point =
      parameter • mvfderiv (I := 𝓡∂ 3) perturbation point := by
    rw [mvfderiv_fun_mul mdifferentiableAt_const hperturbation]
    simp only [mvfderiv_const, smul_zero, zero_add, add_zero]
  unfold gradient
  rw [hderivative, map_smul]

theorem hasDerivAt_unitGradient_sub_smul (data : SmoothInitialData M)
    (function perturbation : M → ℝ) (point : M)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point)
    (hperturbation : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) perturbation point)
    (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    HasDerivAt
      (fun parameter : ℝ => data.unitGradient
        (fun other => function other - parameter * perturbation other) point)
      (-(data.tangentNorm point (data.gradient function point))⁻¹ •
        MetricContraction.normalProjection (data.unitGradient function point)
          (data.gradient perturbation point)) 0 := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  have hnonzero := (data.gradient_eq_zero_iff function point).not.mpr hregular
  have hnorm : data.tangentNorm point (data.gradient function point) =
      ‖data.gradient function point‖ := by
    rw [tangentNorm]
    change Real.sqrt (inner ℝ (data.gradient function point) (data.gradient function point)) = _
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have h := hasDerivAt_normalized_affine (data.gradient function point)
    (-data.gradient perturbation point) hnonzero
  have hfunctionEqual : (fun parameter : ℝ => data.unitGradient
      (fun other => function other - parameter * perturbation other) point) =
      (fun parameter : ℝ => (‖data.gradient function point + parameter • (-data.gradient perturbation point)‖)⁻¹ •
        (data.gradient function point + parameter • (-data.gradient perturbation point))) := by
    funext parameter
    unfold unitGradient
    rw [data.gradient_sub_smul_at function perturbation point hfunction hperturbation parameter]
    have htangentNorm (vector : SpatialTangent point) : data.tangentNorm point vector = ‖vector‖ := by
      rw [tangentNorm]
      change Real.sqrt (inner ℝ vector vector) = _
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rw [htangentNorm]
    simp only [smul_neg, sub_eq_add_neg]
  rw [hfunctionEqual]
  convert h using 1
  rw [hnorm, MetricContraction.normalProjection_apply, unitGradient, hnorm]
  simp only [real_inner_smul_left, inner_neg_right, smul_sub, smul_smul, smul_neg, neg_smul]
  have hnormNonzero : ‖data.gradient function point‖ ≠ 0 := norm_ne_zero_iff.mpr hnonzero
  have hcoefficient : ‖data.gradient function point‖⁻¹ *
      ((‖data.gradient function point‖⁻¹ * inner ℝ (data.gradient function point) (data.gradient perturbation point)) *
        ‖data.gradient function point‖⁻¹) =
    inner ℝ (data.gradient function point) (data.gradient perturbation point) /
      ‖data.gradient function point‖ ^ 3 := by
    field_simp
  simp only [neg_mul, mul_neg, neg_div, hcoefficient]

end SmoothInitialData

namespace EmbeddedSurface

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem differential_surfaceGradient_eq_projection (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (normal : surface.UnitNormalField data)
    (function : M → ℝ) (point : S)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (surface.map point)) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    surface.differential point (surface.surfaceGradient data (function ∘ surface.map) point) =
      MetricContraction.normalProjection (normal.value point)
        (data.gradient function (surface.map point)) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  have hgradient : surface.surfaceGradient data (function ∘ surface.map) point =
      surface.tangentAdjoint data point (data.gradient function (surface.map point)) := by
    apply ext_inner_right ℝ
    intro tangent
    change surface.inducedMetric data point
      (surface.surfaceGradient data (function ∘ surface.map) point) tangent =
      surface.inducedMetric data point
        (surface.tangentAdjoint data point (data.gradient function (surface.map point))) tangent
    rw [surface.surfaceGradient_pairing, surface.tangentAdjoint_pairing, data.gradient_pairing]
    exact mvfderiv_comp_apply point hfunction
      (surface.smoothEmbedding.contMDiff.mdifferentiableAt (by simp)) tangent
  rw [hgradient]
  change ((surface.differential point).comp (surface.tangentAdjoint data point))
    (data.gradient function (surface.map point)) = _
  rw [surface.differential_tangentAdjoint data point (normal.isUnitNormal point)]

theorem UnitNormalField.hasDerivAt_level_normal
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data) (function perturbation : M → ℝ) (point : S)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (surface.map point))
    (hperturbation : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) perturbation (surface.map point))
    (hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0)
    (hnormal : data.unitGradient function (surface.map point) = normal.value point) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    HasDerivAt
      (fun parameter : ℝ => data.unitGradient
        (fun other => function other - parameter * perturbation other) (surface.map point))
      (-(data.tangentNorm (surface.map point) (data.gradient function (surface.map point)))⁻¹ •
        surface.differential point
          (surface.surfaceGradient data (perturbation ∘ surface.map) point)) 0 := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  have h := data.hasDerivAt_unitGradient_sub_smul function perturbation (surface.map point)
    hfunction hperturbation hregular
  rw [hnormal, ← surface.differential_surfaceGradient_eq_projection data normal
    perturbation point hperturbation] at h
  exact h

theorem UnitNormalField.hasDerivAt_initialTensor_tangentialTrace
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data) (function perturbation : M → ℝ) (point : S)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (surface.map point))
    (hperturbation : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) perturbation (surface.map point))
    (hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0)
    (hnormal : data.unitGradient function (surface.map point) = normal.value point) :
    HasDerivAt
      (fun parameter : ℝ => data.intrinsicTrace data.secondFundamentalForm (surface.map point) -
        data.secondFundamentalForm (surface.map point)
          (data.unitGradient (fun other => function other - parameter * perturbation other)
            (surface.map point))
          (data.unitGradient (fun other => function other - parameter * perturbation other)
            (surface.map point)))
      (2 * (data.tangentNorm (surface.map point) (data.gradient function (surface.map point)))⁻¹ *
        data.secondFundamentalForm (surface.map point) (normal.value point)
          (surface.differential point (surface.surfaceGradient data (perturbation ∘ surface.map) point))) 0 := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let normals : ℝ → SpatialTangent (surface.map point) := fun parameter =>
    data.unitGradient (fun other => function other - parameter * perturbation other) (surface.map point)
  have hnormals := normal.hasDerivAt_level_normal function perturbation point
    hfunction hperturbation hregular hnormal
  have hzero : normals 0 = normal.value point := by
    simpa only [normals, zero_mul, sub_zero] using hnormal
  let inverseNorm := (data.tangentNorm (surface.map point) (data.gradient function (surface.map point)))⁻¹
  let tangentGradient := surface.differential point
    (surface.surfaceGradient data (perturbation ∘ surface.map) point)
  have hnormalsTyped : HasDerivAt normals (-inverseNorm • tangentGradient) 0 := hnormals
  have hvalue : HasDerivAt (fun parameter : ℝ =>
      data.secondFundamentalForm (surface.map point) (normals parameter) (normals parameter))
      (data.secondFundamentalForm (surface.map point) (-inverseNorm • tangentGradient) (normal.value point) +
        data.secondFundamentalForm (surface.map point) (normal.value point) (-inverseNorm • tangentGradient)) 0 := by
    simpa only [hzero, add_comm] using
      (ContinuousLinearMap.hasDerivAt_of_bilinear
        (B := data.secondFundamentalForm (surface.map point))
        (fun _ => hnormalsTyped) (fun _ => hnormalsTyped))
  have h := (hasDerivAt_const (0 : ℝ)
    (data.intrinsicTrace data.secondFundamentalForm (surface.map point))).sub hvalue
  convert h using 1
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, zero_sub]
  rw [data.tensor_symmetric (surface.map point) tangentGradient (normal.value point)]
  dsimp only [inverseNorm, tangentGradient]
  ring

end EmbeddedSurface

end

end JSPPenrose
