module

public import JSPPenrose.ConformalScalarCurvature
public import JSPPenrose.SurfaceNormalField

/-!
The derivative of the conformally rescaled normal and the resulting
mean-curvature transformation. The ambient extension only needs to be
differentiable at the point where the curvature is evaluated.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle Manifold Module
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothInitialData

theorem conformal_connection_scaledNormal (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) {normal : SpatialVectorField M} {point : M}
    (hnormal : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (normal x)) point) (direction : SpatialTangent point) :
    (data.conformal factor hsmooth hpositive).connection
        (fun x => (factor x ^ 2)⁻¹ • normal x) point direction =
      (factor point ^ 2)⁻¹ • data.connection normal point direction +
        (2 * (factor point ^ 3)⁻¹) •
          (mvfderiv (I := 𝓡∂ 3) factor point (normal point) • direction -
            data.metric.inner point direction (normal point) • data.gradient factor point) := by
  have hscalar : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x => (factor x ^ 2)⁻¹) point :=
    ((hsmooth.mdifferentiableAt (x := point) (by simp)).pow 2).inv
      (pow_ne_zero _ (hpositive point).ne')
  change (data.conformal factor hsmooth hpositive).connection
    ((fun x => (factor x ^ 2)⁻¹) • normal) point direction = _
  rw [data.conformal_connection_apply factor hsmooth hpositive (hscalar.smul_section hnormal)]
  rw [data.connection.isCovariantDerivativeOnUniv.leibniz hnormal hscalar]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    inverseSquare_derivative factor hsmooth hpositive, Pi.smul_apply', map_smul, smul_eq_mul]
  module

end SmoothInitialData

namespace EmbeddedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem conformal_meanCurvature (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (normal : SpatialVectorField M) (point : S)
    (hnormal : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (normal x)) (surface.map point)) :
    surface.meanCurvature (data.conformal factor hsmooth hpositive)
        (fun x => (factor x ^ 2)⁻¹ • normal x) point =
      (factor (surface.map point) ^ 2)⁻¹ * surface.meanCurvature data normal point +
        (4 * (factor (surface.map point) ^ 3)⁻¹) *
          mvfderiv (I := 𝓡∂ 3) factor (surface.map point) (normal (surface.map point)) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent (surface.map point))
  have hdimension : Module.finrank ℝ (SpatialTangent (surface.map point)) = 3 := by
    change Module.finrank ℝ SpatialPoint = 3
    simp [SpatialPoint]
  have hgradient (vector : SpatialTangent (surface.map point)) :
      data.metric.inner (surface.map point) vector (data.gradient factor (surface.map point)) =
        mvfderiv (I := 𝓡∂ 3) factor (surface.map point) vector := by
    rw [data.metric.symm, data.gradient_pairing]
  have hcontraction : (∑ i, data.metric.inner (surface.map point) (basis i) (normal (surface.map point)) *
      mvfderiv (I := 𝓡∂ 3) factor (surface.map point) (basis i)) =
      mvfderiv (I := 𝓡∂ 3) factor (surface.map point) (normal (surface.map point)) := by
    change (∑ i, inner ℝ (basis i) (normal (surface.map point)) *
      mvfderiv (I := 𝓡∂ 3) factor (surface.map point) (basis i)) = _
    have hrepresentation := basis.sum_repr' (normal (surface.map point))
    apply_fun (mvfderiv (I := 𝓡∂ 3) factor (surface.map point)) at hrepresentation
    simpa only [map_sum, map_smul, smul_eq_mul] using hrepresentation
  have htrace :
      LinearMap.trace ℝ (SpatialTangent (surface.map point))
        ((data.conformal factor hsmooth hpositive).connection
          (fun x => (factor x ^ 2)⁻¹ • normal x) (surface.map point)).toLinearMap =
      (factor (surface.map point) ^ 2)⁻¹ *
        LinearMap.trace ℝ (SpatialTangent (surface.map point))
          (data.connection normal (surface.map point)).toLinearMap +
        (4 * (factor (surface.map point) ^ 3)⁻¹) *
          mvfderiv (I := 𝓡∂ 3) factor (surface.map point) (normal (surface.map point)) := by
    rw [LinearMap.trace_eq_sum_inner _ basis, LinearMap.trace_eq_sum_inner _ basis]
    change (∑ i, data.metric.inner (surface.map point) (basis i)
      ((data.conformal factor hsmooth hpositive).connection
        (fun x => (factor x ^ 2)⁻¹ • normal x) (surface.map point) (basis i))) =
      (factor (surface.map point) ^ 2)⁻¹ *
        (∑ i, data.metric.inner (surface.map point) (basis i)
          (data.connection normal (surface.map point) (basis i))) +
        (4 * (factor (surface.map point) ^ 3)⁻¹) *
          mvfderiv (I := 𝓡∂ 3) factor (surface.map point) (normal (surface.map point))
    simp_rw [data.conformal_connection_scaledNormal factor hsmooth hpositive hnormal]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, hgradient]
    have hunit (i) : data.metric.inner (surface.map point) (basis i) (basis i) = 1 :=
      basis.inner_eq_one i
    simp only [hunit, mul_one, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdimension,
      nsmul_eq_mul]
    rw [hcontraction]
    ring
  have hnormalTerm :
      (data.conformal factor hsmooth hpositive).metric.inner (surface.map point)
          ((factor (surface.map point) ^ 2)⁻¹ • normal (surface.map point))
          ((data.conformal factor hsmooth hpositive).connection
            (fun x => (factor x ^ 2)⁻¹ • normal x) (surface.map point)
            ((factor (surface.map point) ^ 2)⁻¹ • normal (surface.map point))) =
        (factor (surface.map point) ^ 2)⁻¹ * data.metric.inner (surface.map point)
          (normal (surface.map point))
          (data.connection normal (surface.map point) (normal (surface.map point))) := by
    rw [data.conformal_metric_inner,
      data.conformal_connection_scaledNormal factor hsmooth hpositive hnormal]
    simp only [map_smul, smul_apply, smul_eq_mul, map_add, map_sub, hgradient]
    field_simp [(hpositive (surface.map point)).ne']
    ring
  rw [surface.meanCurvature_eq, surface.meanCurvature_eq, htrace]
  change _ - (data.conformal factor hsmooth hpositive).metric.inner (surface.map point)
    ((factor (surface.map point) ^ 2)⁻¹ • normal (surface.map point))
    ((data.conformal factor hsmooth hpositive).connection
      (fun x => (factor x ^ 2)⁻¹ • normal x) (surface.map point)
      ((factor (surface.map point) ^ 2)⁻¹ • normal (surface.map point))) = _
  rw [hnormalTerm]
  ring

end EmbeddedSurface

end

end JSPPenrose
