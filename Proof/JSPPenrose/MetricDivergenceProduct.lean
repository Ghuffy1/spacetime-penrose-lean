module

public import JSPPenrose.ConnectionRiccati
public import JSPPenrose.Hessian

/-!
Product, addition and subtraction rules for the divergence of actual
smooth tangent fields with the original metric connection.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem vectorDivergence_smul (data : SmoothInitialData M)
    {scalar : M → ℝ} {field : SpatialVectorField M} {point : M}
    (hscalar : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) scalar point)
    (hfield : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) point) :
    data.vectorDivergence (scalar • field) point =
      scalar point * data.vectorDivergence field point +
        mvfderiv (I := 𝓡∂ 3) scalar point (field point) := by
  unfold vectorDivergence
  rw [data.connection.isCovariantDerivativeOnUniv.leibniz hfield hscalar]
  change LinearMap.trace ℝ (SpatialTangent point)
    (scalar point • (data.connection field point).toLinearMap +
      (mvfderiv (I := 𝓡∂ 3) scalar point).toLinearMap.smulRight (field point)) = _
  simp only [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul,
    ContinuousLinearMap.coe_coe]

theorem vectorDivergence_add (data : SmoothInitialData M)
    {first second : SpatialVectorField M} {point : M}
    (hfirst : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun other => TotalSpace.mk' SpatialPoint other (first other)) point)
    (hsecond : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun other => TotalSpace.mk' SpatialPoint other (second other)) point) :
    data.vectorDivergence (first + second) point =
      data.vectorDivergence first point + data.vectorDivergence second point := by
  unfold vectorDivergence
  rw [data.connection.isCovariantDerivativeOnUniv.add hfirst hsecond]
  change LinearMap.trace ℝ (SpatialTangent point)
    ((data.connection first point).toLinearMap + (data.connection second point).toLinearMap) = _
  exact map_add _ _ _

theorem vectorDivergence_neg (data : SmoothInitialData M)
    {field : SpatialVectorField M} {point : M}
    (hfield : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) point) :
    data.vectorDivergence (-field) point = -data.vectorDivergence field point := by
  have hequal : (-field : SpatialVectorField M) = (-1 : ℝ) • field := by
    funext other
    simp only [Pi.neg_apply, Pi.smul_apply, neg_one_smul]
  have hconnection := data.connection.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ) hfield
  unfold vectorDivergence
  rw [hequal, hconnection]
  change LinearMap.trace ℝ (SpatialTangent point) ((-1 : ℝ) • (data.connection field point).toLinearMap) = _
  rw [map_smul]
  simp only [smul_eq_mul, neg_one_mul]

theorem vectorDivergence_sub (data : SmoothInitialData M)
    {first second : SpatialVectorField M} {point : M}
    (hfirst : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun other => TotalSpace.mk' SpatialPoint other (first other)) point)
    (hsecond : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun other => TotalSpace.mk' SpatialPoint other (second other)) point) :
    data.vectorDivergence (first - second) point =
      data.vectorDivergence first point - data.vectorDivergence second point := by
  rw [sub_eq_add_neg, data.vectorDivergence_add hfirst (mdifferentiableAt_neg_section hsecond),
    data.vectorDivergence_neg hsecond, sub_eq_add_neg]

end

end JSPPenrose.SmoothInitialData
