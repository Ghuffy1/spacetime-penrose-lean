module

public import JSPPenrose.AmbientCurvatureSymmetry

/-!
The uncontracted Riccati identity for the actual Levi-Civita connection.
The correction differentiating the direction field is kept explicitly.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def vectorDivergence (data : SmoothInitialData M) (field : SpatialVectorField M)
    (point : M) : ℝ :=
  LinearMap.trace ℝ (SpatialTangent point) (data.connection field point).toLinearMap

theorem connection_riccati_on_fields (data : SmoothInitialData M)
    {normal direction : SpatialVectorField M} {point : M}
    (hnormal : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (normal x)) point)
    (hdirection : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (direction x)) point) :
    data.connection (data.covariantDerivative direction normal) point (normal point) -
        data.connection normal point (data.connection direction point (normal point)) =
      data.connection (data.covariantDerivative normal normal) point (direction point) -
        data.connection normal point (data.connection normal point (direction point)) +
        data.riemannTensor point (normal point) (direction point) (normal point) := by
  have htorsion := data.connection_torsion_free
    (hnormal.mdifferentiableAt (by simp)) (hdirection.mdifferentiableAt (by simp))
  have hbracket := congrArg (data.connection normal point) htorsion
  simp only [map_sub] at hbracket
  have hcurvature : data.riemannTensor point (normal point) (direction point) (normal point) =
      data.connection (data.covariantDerivative direction normal) point (normal point) -
        data.connection (data.covariantDerivative normal normal) point (direction point) -
        data.connection normal point (VectorField.mlieBracket (𝓡∂ 3) normal direction point) := by
    rw [data.riemannTensor_apply, data.riemannValue_eq hnormal hdirection hnormal]
    rfl
  rw [hcurvature, ← hbracket]
  abel

theorem connection_riccati_with_fixed_vector (data : SmoothInitialData M)
    {normal : SpatialVectorField M} {point : M}
    (hnormal : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (normal x)) point)
    (vector : SpatialTangent point) :
    data.connection (data.covariantDerivative (extend SpatialPoint vector) normal)
        point (normal point) -
      data.connection normal point (data.connection (extend SpatialPoint vector) point (normal point)) =
      data.connection (data.covariantDerivative normal normal) point vector -
        (data.connection normal point).comp (data.connection normal point) vector +
        data.riemannTensor point (normal point) vector (normal point) := by
  simpa only [extend_apply_self, ContinuousLinearMap.comp_apply] using
    data.connection_riccati_on_fields hnormal
      (contMDiffAt_extend (𝓡∂ 3) SpatialPoint vector (k := ∞))

end

end JSPPenrose.SmoothInitialData
