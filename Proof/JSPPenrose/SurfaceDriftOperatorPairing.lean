import JSPPenrose.SurfaceDriftForm
import JSPPenrose.StabilityGreenIdentity

/-!
The completed surface drift form agrees on smooth generators with the
actual intrinsic differential operator and its scalar shifts.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy.H1

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfaceDriftOperatorPairingInstance0 : MeasurableSpace M := borel M
local instance surfaceDriftOperatorPairingInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfaceDriftOperatorPairingInstance2 : MeasurableSpace S := borel S
local instance surfaceDriftOperatorPairingInstance3 : BorelSpace S := ⟨rfl⟩

theorem driftForm_coe_eq_operator (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (function test : EnergyGenerator surface data) :
    driftForm surface data potential hpotential field hfield (function : H1 surface data) test =
      ∫ point, surface.surfaceDriftOperator data potential field
        (EnergyGenerator.toSmooth surface data function) point *
          (EnergyGenerator.toSmooth surface data test : S → ℝ) point
        ∂surface.inducedAreaMeasure data := by
  let scalar := EnergyGenerator.toSmooth surface data function
  let scalarTest := EnergyGenerator.toSmooth surface data test
  let coefficient := driftZerothCoefficient surface data potential field
  let hcoefficient := driftZerothCoefficient_continuous surface data potential hpotential field hfield
  have hlaplacian : Continuous (surface.surfaceLaplacian data scalar) :=
    (show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceLaplacian data scalar) from
      fun point => surface.surfaceLaplacian_smoothAt data (scalar.property.contMDiffAt (x := point))).continuous
  have hderivative := directionalValue_continuous field hfield scalar
  have hlapTerm := surface.continuous_integrable_inducedArea data (scalarTest.property.continuous.mul hlaplacian)
  have hderivativeTerm := surface.continuous_integrable_inducedArea data
    (hderivative.mul scalarTest.property.continuous)
  have hcoefficientTerm := surface.continuous_integrable_inducedArea data
    ((hcoefficient.mul scalar.property.continuous).mul scalarTest.property.continuous)
  have hgreenSymmetry :
      (∫ point, gradientPairing surface data scalar scalarTest.val point ∂surface.inducedAreaMeasure data) =
        -(∫ point, scalarTest.val point * surface.surfaceLaplacian data scalar.val point
          ∂surface.inducedAreaMeasure data) := by
    have hswap :
        (∫ point, gradientPairing surface data scalar scalarTest.val point ∂surface.inducedAreaMeasure data) =
        ∫ point, surface.inducedMetric data point (surface.surfaceGradient data scalarTest.val point)
          (surface.surfaceGradient data scalar.val point) ∂surface.inducedAreaMeasure data := by
      apply integral_congr_ae
      exact Eventually.of_forall fun point => surface.inducedMetric_symmetric data point _ _
    rw [hswap]
    exact surface.integral_surface_gradient_pairing data scalar scalarTest scalar.property scalarTest.property
  have hderivativePairing :
      inner ℝ (directionalLp surface data field hfield function) (EnergyGenerator.valueLp surface data test) =
        ∫ point, directionalValue field scalar.val point * scalarTest.val point ∂surface.inducedAreaMeasure data := by
    rw [JSPPenrose.SurfaceEnergy.surface_real_inner]
    apply integral_congr_ae
    filter_upwards [directionalLp_ae surface data field hfield function,
      EnergyGenerator.valueLp_ae surface data test] with point hd ht
    rw [hd, ht]
  have hcoefficientPairing :
      inner ℝ (coefficientMap surface data coefficient hcoefficient
        (EnergyGenerator.valueLp surface data function)) (EnergyGenerator.valueLp surface data test) =
      ∫ point, coefficient point * scalar.val point * scalarTest.val point ∂surface.inducedAreaMeasure data := by
    rw [coefficientMap_inner]
    apply integral_congr_ae
    filter_upwards [EnergyGenerator.valueLp_ae surface data function,
      EnergyGenerator.valueLp_ae surface data test] with point hf ht
    rw [hf, ht]
  rw [driftForm_apply, dirichletForm_coe, directionalMap_coe, valueMap_coe, valueMap_coe,
    hgreenSymmetry, hderivativePairing]
  change -(∫ point, scalarTest.val point * surface.surfaceLaplacian data scalar.val point
      ∂surface.inducedAreaMeasure data) +
    2 * (∫ point, directionalValue field scalar.val point * scalarTest.val point ∂surface.inducedAreaMeasure data) +
    inner ℝ (coefficientMap surface data coefficient hcoefficient
      (EnergyGenerator.valueLp surface data function)) (EnergyGenerator.valueLp surface data test) = _
  rw [hcoefficientPairing]
  calc
    _ = ∫ point, -(scalarTest.val point * surface.surfaceLaplacian data scalar.val point) +
        2 * (directionalValue field scalar.val point * scalarTest.val point) +
        coefficient point * scalar.val point * scalarTest.val point ∂surface.inducedAreaMeasure data := by
      erw [integral_add (hlapTerm.neg.add (hderivativeTerm.const_mul 2)) hcoefficientTerm,
        integral_add hlapTerm.neg (hderivativeTerm.const_mul 2), integral_neg, integral_const_mul]
      rfl
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun point => by
        dsimp only [EmbeddedSurface.surfaceDriftOperator]
        erw [surface.inducedMetric_symmetric data point,
          surface.surfaceGradient_pairing data scalar]
        change -(scalarTest.val point * surface.surfaceLaplacian data scalar.val point) +
          2 * (mvfderiv (I := 𝓡 2) scalar.val point (field point) * scalarTest.val point) +
          (potential point + surface.surfaceDivergence data field point -
            surface.inducedMetric data point (field point) (field point)) * scalar.val point * scalarTest.val point = _
        ring

theorem shiftedDriftForm_coe_eq_operator (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (shift : ℝ) (function test : EnergyGenerator surface data) :
    shiftedDriftForm surface data potential hpotential field hfield shift (function : H1 surface data) test =
      ∫ point, (surface.surfaceDriftOperator data potential field
        (EnergyGenerator.toSmooth surface data function) point +
          shift * (EnergyGenerator.toSmooth surface data function : S → ℝ) point) *
            (EnergyGenerator.toSmooth surface data test : S → ℝ) point
        ∂surface.inducedAreaMeasure data := by
  let scalar := EnergyGenerator.toSmooth surface data function
  let scalarTest := EnergyGenerator.toSmooth surface data test
  have hlaplacian : Continuous (surface.surfaceLaplacian data scalar) :=
    (show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceLaplacian data scalar) from
      fun point => surface.surfaceLaplacian_smoothAt data (scalar.property.contMDiffAt (x := point))).continuous
  have hoperator : Continuous (surface.surfaceDriftOperator data potential field scalar) := by
    have hformula : surface.surfaceDriftOperator data potential field scalar =
        (fun point => -surface.surfaceLaplacian data scalar.val point + 2 * directionalValue field scalar.val point +
          driftZerothCoefficient surface data potential field point * scalar.val point) := by
      funext point
      unfold EmbeddedSurface.surfaceDriftOperator
      rw [surface.inducedMetric_symmetric data point, surface.surfaceGradient_pairing data scalar]
      rfl
    rw [hformula]
    exact (hlaplacian.neg.add (continuous_const.mul (directionalValue_continuous field hfield scalar))).add
      ((driftZerothCoefficient_continuous surface data potential hpotential field hfield).mul scalar.property.continuous)
  have hterm := surface.continuous_integrable_inducedArea data (hoperator.mul scalarTest.property.continuous)
  have hvalue := surface.continuous_integrable_inducedArea data
    (scalar.property.continuous.mul scalarTest.property.continuous)
  rw [shiftedDriftForm_apply, driftForm_coe_eq_operator, valueMap_coe, valueMap_coe,
    EnergyGenerator.valueLp, EnergyGenerator.valueLp, EllipticPdes.H1Graph.inner_toLp_toLp]
  simp only [Real.inner_apply]
  erw [← integral_const_mul, ← integral_add hterm (hvalue.const_mul shift)]
  apply integral_congr_ae
  exact Eventually.of_forall fun point => by simp only [Pi.mul_apply]; ring

end

end JSPPenrose.SurfaceEnergy.H1
