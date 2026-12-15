module

public import JSPPenrose.SurfaceScalarCalculus

/-!
Pointwise ground-state transformation for the drift operator of the actual
induced surface metric. The drift field is the metric dual of the one-form.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem surfaceDivergence_sub (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {first second : SurfaceVectorField S} {point : S}
    (hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (first x)) point)
    (hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (second x)) point) :
    surface.surfaceDivergence data (first - second) point =
      surface.surfaceDivergence data first point - surface.surfaceDivergence data second point := by
  have hnegative := hsecond.neg_section
  have hadd := (surface.surfaceConnection data).isCovariantDerivativeOnUniv.add
    (hfirst.mdifferentiableAt (by simp)) (hnegative.mdifferentiableAt (by simp))
  have hneg := (surface.surfaceConnection data).isCovariantDerivativeOnUniv.smul_const
    (-1 : ℝ) (hsecond.mdifferentiableAt (by simp))
  simp only [neg_one_smul] at hneg
  change LinearMap.trace ℝ (SurfaceTangent point)
      (surface.surfaceConnection data (first - second) point).toLinearMap = _
  rw [sub_eq_add_neg, hadd, hneg]
  change LinearMap.trace ℝ (SurfaceTangent point)
      ((surface.surfaceConnection data first point).toLinearMap +
        -(surface.surfaceConnection data second point).toLinearMap) = _
  rw [map_add, map_neg]
  rfl

theorem surface_reciprocal_derivative (function : S → ℝ) {point : S}
    (hfunction : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) function point)
    (hnonzero : function point ≠ 0) (vector : SurfaceTangent point) :
    mvfderiv (I := 𝓡 2) (fun x => (function x)⁻¹) point vector =
      -((function point) ^ 2)⁻¹ * mvfderiv (I := 𝓡 2) function point vector := by
  have h := (hfunction.hasMFDerivAt.inv hnonzero).mfderiv
  have hreal : mvfderiv (I := 𝓡 2) (fun x => (function x)⁻¹) point =
      -((function point) ^ 2)⁻¹ • mvfderiv (I := 𝓡 2) function point := by
    simpa only [mvfderiv, NormedSpace.fromTangentSpace, tangentSpaceCastModel] using! h
  simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul] using
    congrArg (fun derivative : SurfaceTangent point →L[ℝ] ℝ => derivative vector) hreal

def surfaceLogarithmicGradient (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : S → ℝ) : SurfaceVectorField S :=
  fun point => (function point)⁻¹ • surface.surfaceGradient data function point

theorem surfaceLogarithmicGradient_smoothAt (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {function : S → ℝ} {point : S}
    (hfunction : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ function point)
    (hnonzero : function point ≠ 0) :
    ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x
        (surface.surfaceLogarithmicGradient data function x)) point :=
  (hfunction.inv₀ hnonzero).smul_section (surface.surfaceGradient_smoothAt data hfunction)

theorem surfaceDivergence_logarithmicGradient (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {function : S → ℝ} {point : S}
    (hfunction : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ function point)
    (hnonzero : function point ≠ 0) :
    surface.surfaceDivergence data (surface.surfaceLogarithmicGradient data function) point =
      (function point)⁻¹ * surface.surfaceLaplacian data function point -
        ((function point) ^ 2)⁻¹ * surface.inducedMetric data point
          (surface.surfaceGradient data function point) (surface.surfaceGradient data function point) := by
  have hreciprocal := (hfunction.inv₀ hnonzero).mdifferentiableAt (by simp)
  have hgradient := (surface.surfaceGradient_smoothAt data hfunction).mdifferentiableAt (by simp)
  change surface.surfaceDivergence data
    ((fun x => (function x)⁻¹) • surface.surfaceGradient data function) point = _
  rw [surface.surfaceDivergence_smul data hreciprocal hgradient,
    surface_reciprocal_derivative function (hfunction.mdifferentiableAt (by simp)) hnonzero,
    ← surface.surfaceGradient_pairing data function]
  change (function point)⁻¹ * surface.surfaceLaplacian data function point + _ = _
  ring

def surfaceDriftOperator (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (drift : SurfaceVectorField S) (function : S → ℝ) (point : S) : ℝ :=
  -surface.surfaceLaplacian data function point +
    2 * surface.inducedMetric data point (drift point) (surface.surfaceGradient data function point) +
    (potential point + surface.surfaceDivergence data drift point -
      surface.inducedMetric data point (drift point) (drift point)) * function point

def surfaceGroundStateDrift (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (drift : SurfaceVectorField S) (function : S → ℝ) : SurfaceVectorField S :=
  drift - surface.surfaceLogarithmicGradient data function

theorem surfaceGroundStateDrift_identity (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (potential : S → ℝ) (drift : SurfaceVectorField S)
    {function : S → ℝ} {point : S}
    (hfunction : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ function point)
    (hnonzero : function point ≠ 0)
    (hdrift : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (drift x)) point) :
    potential point +
      surface.surfaceDivergence data (surface.surfaceGroundStateDrift data drift function) point -
      surface.inducedMetric data point (surface.surfaceGroundStateDrift data drift function point)
        (surface.surfaceGroundStateDrift data drift function point) =
      surface.surfaceDriftOperator data potential drift function point / function point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  have hlog := surface.surfaceLogarithmicGradient_smoothAt data hfunction hnonzero
  change potential point +
      surface.surfaceDivergence data (drift - surface.surfaceLogarithmicGradient data function) point -
      surface.inducedMetric data point
        (drift point - (function point)⁻¹ • surface.surfaceGradient data function point)
        (drift point - (function point)⁻¹ • surface.surfaceGradient data function point) = _
  rw [surface.surfaceDivergence_sub data hdrift hlog,
    surface.surfaceDivergence_logarithmicGradient data hfunction hnonzero]
  change potential point +
      (surface.surfaceDivergence data drift point -
        ((function point)⁻¹ * surface.surfaceLaplacian data function point -
          ((function point) ^ 2)⁻¹ * inner ℝ (surface.surfaceGradient data function point)
            (surface.surfaceGradient data function point))) -
      inner ℝ (drift point - (function point)⁻¹ • surface.surfaceGradient data function point)
        (drift point - (function point)⁻¹ • surface.surfaceGradient data function point) = _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, inner_smul_right,
    real_inner_comm (surface.surfaceGradient data function point) (drift point)]
  unfold surfaceDriftOperator
  change _ = (-surface.surfaceLaplacian data function point +
    2 * inner ℝ (drift point) (surface.surfaceGradient data function point) +
    (potential point + surface.surfaceDivergence data drift point -
      inner ℝ (drift point) (drift point)) * function point) / function point
  field_simp [hnonzero]
  rw [real_inner_comm (drift point) (surface.surfaceGradient data function point)]
  ring

theorem surfaceGroundStateDrift_of_eigenfunction (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (potential : S → ℝ) (drift : SurfaceVectorField S)
    (function : S → ℝ) (eigenvalue : ℝ) (point : S)
    (hfunction : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ function point)
    (hpositive : 0 < function point)
    (hdrift : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (drift x)) point)
    (heigenfunction : surface.surfaceDriftOperator data potential drift function point =
      eigenvalue * function point) :
    potential point +
      surface.surfaceDivergence data (surface.surfaceGroundStateDrift data drift function) point -
      surface.inducedMetric data point (surface.surfaceGroundStateDrift data drift function point)
        (surface.surfaceGroundStateDrift data drift function point) = eigenvalue := by
  rw [surface.surfaceGroundStateDrift_identity data potential drift hfunction hpositive.ne' hdrift,
    heigenfunction, mul_div_cancel_right₀ eigenvalue hpositive.ne']

end

end JSPPenrose.EmbeddedSurface
