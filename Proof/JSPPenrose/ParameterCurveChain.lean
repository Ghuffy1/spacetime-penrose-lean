module

public import JSPPenrose.GlobalInitialData
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
The scalar chain rule for a jointly differentiable parameter-dependent
function evaluated along an ambient curve. Both contributions are kept
as derivatives of the actual slices.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem hasDerivAt_parameter_curve (function : ℝ × M → ℝ) (curve : ℝ → M) (time : ℝ)
    (hfunction : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) function (time, curve time))
    (velocity : SpatialTangent (curve time))
    (hcurve : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) curve time
      ((1 : ℝ →L[ℝ] ℝ).smulRight velocity)) :
    HasDerivAt (fun parameter => function (parameter, curve parameter))
      (deriv (fun parameter => function (parameter, curve time)) time +
        mvfderiv (I := 𝓡∂ 3) (fun point => function (time, point)) (curve time) velocity) time := by
  let derivative := mvfderiv (I := 𝓘(ℝ, ℝ).prod (𝓡∂ 3)) function (time, curve time)
  have hpath := (hasMFDerivAt_id time).prodMk hcurve
  have hscalar := hfunction.comp time hpath.mdifferentiableAt
  have hchain := mvfderiv_comp time hfunction hpath.mdifferentiableAt
  rw [mvfderiv_eq_fderiv] at hchain
  have hvalue := congrArg (fun map : ℝ →L[ℝ] ℝ => map 1) hchain
  rw [hpath.mfderiv] at hvalue
  dsimp only [ContinuousLinearMap.prod, ContinuousLinearMap.id,
    ContinuousLinearMap.smulRight, LinearMap.prod, LinearMap.id, LinearMap.smulRight] at hvalue
  have hvalue : fderiv ℝ (fun parameter => function (parameter, curve parameter)) time 1 =
      derivative (1, velocity) := by
    simp +instances only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
      NormedSpace.fromTangentSpace, tangentSpaceCastModel, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, Function.prod_apply, Function.comp_apply,
      one_smul, id_eq] at hvalue
    change fderiv ℝ (fun parameter => function (parameter, curve parameter)) time 1 =
      derivative (1, (1 : ℝ) • velocity) at hvalue
    simpa only [one_smul] using hvalue
  have hparameterPath : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡∂ 3))
      (fun parameter : ℝ => (parameter, curve time)) time
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] SpatialTangent (curve time))) := by
    exact (hasMFDerivAt_id time).prodMk (hasMFDerivAt_const (curve time) time)
  have hparameterSmooth := hfunction.comp time hparameterPath.mdifferentiableAt
  have hparameterChain := mvfderiv_comp time hfunction hparameterPath.mdifferentiableAt
  rw [mvfderiv_eq_fderiv] at hparameterChain
  have hparameterValue := congrArg (fun map : ℝ →L[ℝ] ℝ => map 1) hparameterChain
  rw [hparameterPath.mfderiv] at hparameterValue
  dsimp only [ContinuousLinearMap.prod, ContinuousLinearMap.id,
    LinearMap.prod, LinearMap.id] at hparameterValue
  have hparameterValue : fderiv ℝ (fun parameter => function (parameter, curve time)) time 1 =
      derivative (1, 0) := by
    simpa +instances only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_mk',
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
      NormedSpace.fromTangentSpace, tangentSpaceCastModel, Function.prod_apply,
      Function.comp_apply, zero_apply, id_eq] using! hparameterValue
  have hparameterDerivative : deriv (fun parameter => function (parameter, curve time)) time =
      derivative (1, 0) := by
    rw [← hparameterValue]
    exact ((mdifferentiableAt_iff_differentiableAt.mp hparameterSmooth).hasFDerivAt.hasDerivAt).deriv
  have hspatialPath : HasMFDerivAt (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡∂ 3))
      (fun point : M => (time, point)) (curve time)
      ((0 : SpatialTangent (curve time) →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ (SpatialTangent (curve time)))) := by
    exact (hasMFDerivAt_const time (curve time)).prodMk (hasMFDerivAt_id (curve time))
  have hspatialChain := mvfderiv_comp (curve time) hfunction hspatialPath.mdifferentiableAt
  have hspatialValue := congrArg
    (fun map : SpatialTangent (curve time) →L[ℝ] ℝ => map velocity) hspatialChain
  rw [hspatialPath.mfderiv] at hspatialValue
  dsimp only [ContinuousLinearMap.prod, ContinuousLinearMap.id,
    LinearMap.prod, LinearMap.id] at hspatialValue
  have hspatialValue :
      mvfderiv (I := 𝓡∂ 3) (fun point => function (time, point)) (curve time) velocity =
        derivative (0, velocity) := by
    simpa +instances only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_mk',
      Function.prod_apply, Function.comp_apply, zero_apply, id_eq] using! hspatialValue
  have hresult := (mdifferentiableAt_iff_differentiableAt.mp hscalar).hasFDerivAt.hasDerivAt
  change HasDerivAt (fun parameter => function (parameter, curve parameter))
    (fderiv ℝ (fun parameter => function (parameter, curve parameter)) time 1) time at hresult
  rw [hvalue] at hresult
  rw [hparameterDerivative, hspatialValue]
  convert hresult using 1
  change derivative (1, 0) + derivative (0, velocity) = derivative (1, velocity)
  rw [← map_add]
  congr 1
  apply Prod.ext
  · change (1 : ℝ) + 0 = 1
    exact add_zero 1
  · change (0 : SpatialTangent (curve time)) + velocity = velocity
    exact zero_add velocity

end

end JSPPenrose
