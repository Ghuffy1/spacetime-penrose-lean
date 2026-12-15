module

public import JSPPenrose.ParameterCurveChain

/-!
The initial velocity of a time-dependent map evaluated along a moving
point. When the zero-time slice is the identity, the two actual tangent
velocities add.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem hasMFDerivAt_parameter_curve_of_identity_slice
    (family : ℝ × M → M) (hzero : ∀ point, family (0, point) = point)
    (point : M)
    (hfamily : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) family (0, point))
    (firstVelocity : SpatialTangent point)
    (hfirst : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun time : ℝ => family (time, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight firstVelocity))
    (curve : ℝ → M) (hcurveZero : curve 0 = point)
    (secondVelocity : SpatialTangent point)
    (hcurve : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) curve 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight secondVelocity)) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun time : ℝ => family (time, curve time)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (firstVelocity + secondVelocity)) := by
  let derivative := mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) family (0, point)
  have hparameterPath : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡∂ 3))
      (fun time : ℝ => (time, point)) 0
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] SpatialTangent point)) :=
    (hasMFDerivAt_id (0 : ℝ)).prodMk (hasMFDerivAt_const point (0 : ℝ))
  have hfirstChain := hfamily.hasMFDerivAt.comp 0 hparameterPath
  have hfirstValue : derivative (1, 0) = firstVelocity := by
    have hvalue := congrArg
      (fun linear : ℝ →L[ℝ] SpatialTangent point => linear 1)
      (hasMFDerivAt_unique hfirstChain hfirst)
    dsimp only [ContinuousLinearMap.comp, ContinuousLinearMap.prod,
      ContinuousLinearMap.id, ContinuousLinearMap.smulRight,
      LinearMap.comp, LinearMap.prod, LinearMap.id, LinearMap.smulRight] at hvalue
    simp +instances only [derivative, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, Function.prod_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, one_smul,
      zero_apply, id_eq] at hvalue
    change derivative (1, 0) = (1 : ℝ) • firstVelocity at hvalue
    simpa only [one_smul] using hvalue
  have hspatialPath : HasMFDerivAt (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡∂ 3))
      (fun other : M => ((0 : ℝ), other)) point
      ((0 : SpatialTangent point →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ (SpatialTangent point))) :=
    (hasMFDerivAt_const (0 : ℝ) point).prodMk (hasMFDerivAt_id point)
  have hspatialChain := hfamily.hasMFDerivAt.comp point hspatialPath
  have hspatialIdentity : (fun other : M => family (0, other)) = id := funext hzero
  simp only [Function.comp_def] at hspatialChain
  rw [hspatialIdentity] at hspatialChain
  have hsecondValue : derivative (0, secondVelocity) = secondVelocity := by
    simpa +instances only [derivative, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.zero_apply] using!
        congrArg (fun linear : SpatialTangent point →L[ℝ] SpatialTangent point =>
          linear secondVelocity) (hasMFDerivAt_unique hspatialChain (hasMFDerivAt_id point))
  have hfamilyAtCurve : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3)
      family (0, curve 0) := by rwa [hcurveZero]
  have hcombined := hfamilyAtCurve.hasMFDerivAt.comp 0
    ((hasMFDerivAt_id (0 : ℝ)).prodMk hcurve)
  apply hcombined.congr_mfderiv
  change ((mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) family (0, curve 0)).comp
    ((ContinuousLinearMap.id ℝ ℝ).prod ((1 : ℝ →L[ℝ] ℝ).smulRight secondVelocity)) :
      ℝ →L[ℝ] SpatialTangent point) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (firstVelocity + secondVelocity)
  apply ContinuousLinearMap.ext
  intro scalar
  change mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) family (0, curve 0)
    (scalar, scalar • secondVelocity) = scalar • (firstVelocity + secondVelocity)
  rw [hcurveZero]
  change derivative (scalar, scalar • secondVelocity) = _
  have hsplit : (scalar, scalar • secondVelocity) =
      scalar • (1, (0 : SpatialTangent point)) + scalar • (0, secondVelocity) := by
    apply Prod.ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, hfirstValue, hsecondValue, smul_add]

end

end JSPPenrose
