import JSPPenrose.SurfaceDriftOperatorPairing
import JSPPenrose.StabilityValueInjective

/-!
A smooth representative of an actual surface drift variational solution
satisfies its classical equation. The proof identifies the same completed
energy vector and tests the equation against its smooth residual.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfaceSmoothDriftEquationInstance0 : MeasurableSpace M := borel M
local instance surfaceSmoothDriftEquationInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfaceSmoothDriftEquationInstance2 : MeasurableSpace S := borel S
local instance surfaceSmoothDriftEquationInstance3 : BorelSpace S := ⟨rfl⟩

omit [T2Space M] [T2Space S] [CompactSpace S] in
theorem surfaceDriftOperator_contMDiff (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (potential : S → ℝ)
    (hpotential : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ potential)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (function : S → ℝ) (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceDriftOperator data potential field function) := by
  have hlaplacian : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceLaplacian data function) :=
    fun point => surface.surfaceLaplacian_smoothAt data hfunction.contMDiffAt
  have hdirectional : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (directionalValue field function) :=
    fun point => hfunction.contMDiffAt.mvfderiv hfield.contMDiffAt (by simp)
  have hdivergence : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceDivergence data field) :=
    fun point => surface.surfaceDivergence_smoothAt data hfield.contMDiffAt
  have hsize : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fieldSizeSq surface data field) :=
    fun point => surface.contMDiffAt_inducedMetric_apply data hfield.contMDiffAt hfield.contMDiffAt
  have hformula : surface.surfaceDriftOperator data potential field function =
      (fun point => -surface.surfaceLaplacian data function point +
        2 * directionalValue field function point +
        driftZerothCoefficient surface data potential field point * function point) := by
    funext point
    unfold EmbeddedSurface.surfaceDriftOperator
    rw [surface.inducedMetric_symmetric data point, surface.surfaceGradient_pairing data function]
    rfl
  rw [hformula]
  exact (hlaplacian.neg.add (contMDiff_const.mul hdirectional)).add
    (((hpotential.add hdivergence).sub hsize).mul hfunction)

theorem H1.eq_generator_of_smooth_representative (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (value : H1 surface data) (function : smoothFunctions S)
    (hrepresentative : (function : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
      H1.valueMap surface data value) :
    value = ((show EnergyGenerator surface data from function) : H1 surface data) := by
  apply H1.valueMap_injective surface data
  rw [H1.valueMap_coe]
  apply Lp.ext
  exact Filter.EventuallyEq.trans hrepresentative.symm
    (EnergyGenerator.valueLp_ae surface data function).symm

theorem H1.classical_equation_of_smooth_representative (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (potential : S → ℝ)
    (hpotential : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ potential)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (shift : ℝ) (source : Lp ℝ 2 (surface.inducedAreaMeasure data))
    (sourceFunction : smoothFunctions S)
    (hsource : (source : S → ℝ) =ᵐ[surface.inducedAreaMeasure data] sourceFunction)
    (value : H1 surface data) (function : smoothFunctions S)
    (hrepresentative : (function : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
      H1.valueMap surface data value)
    (hequation : ∀ test : H1 surface data,
      H1.shiftedDriftForm surface data potential hpotential.continuous field hfield shift value test =
        inner ℝ source (H1.valueMap surface data test)) :
    ∀ point, surface.surfaceDriftOperator data potential field function.val point +
      shift * function.val point = sourceFunction.val point := by
  let : Measure.IsOpenPosMeasure (surface.inducedAreaMeasure data) :=
    surface.inducedAreaMeasure_isOpenPosMeasure data
  let operatorValue : S → ℝ := fun point =>
    surface.surfaceDriftOperator data potential field function.val point + shift * function.val point
  have hoperator : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ operatorValue :=
    (surfaceDriftOperator_contMDiff surface data potential hpotential field hfield function
      function.property).add (contMDiff_const.mul function.property)
  let residual : smoothFunctions S := ⟨operatorValue - sourceFunction, hoperator.sub sourceFunction.property⟩
  have hvalue := H1.eq_generator_of_smooth_representative surface data value function hrepresentative
  have hsourceClass : source = EnergyGenerator.valueLp surface data sourceFunction := by
    apply Lp.ext
    exact Filter.EventuallyEq.trans hsource (EnergyGenerator.valueLp_ae surface data sourceFunction).symm
  have htest := hequation ((show EnergyGenerator surface data from residual) : H1 surface data)
  rw [hvalue, H1.shiftedDriftForm_coe_eq_operator, H1.valueMap_coe, hsourceClass,
    EnergyGenerator.valueLp, EnergyGenerator.valueLp, EllipticPdes.H1Graph.inner_toLp_toLp] at htest
  simp only [Real.inner_apply] at htest
  have hleft := surface.continuous_integrable_inducedArea data
    (hoperator.continuous.mul residual.property.continuous)
  have hright := surface.continuous_integrable_inducedArea data
    (sourceFunction.property.continuous.mul residual.property.continuous)
  have hzeroIntegral : (∫ point, (residual.val point) ^ 2 ∂surface.inducedAreaMeasure data) = 0 := by
    calc
      _ = (∫ point, operatorValue point * residual.val point ∂surface.inducedAreaMeasure data) -
          (∫ point, sourceFunction.val point * residual.val point ∂surface.inducedAreaMeasure data) := by
        erw [← integral_sub hleft hright]
        apply integral_congr_ae
        exact Eventually.of_forall fun point => by
          change (operatorValue point - sourceFunction.val point) ^ 2 =
            operatorValue point * (operatorValue point - sourceFunction.val point) -
              sourceFunction.val point * (operatorValue point - sourceFunction.val point)
          ring
      _ = 0 := sub_eq_zero.mpr htest
  have hzeroAE : (residual : S → ℝ) =ᵐ[surface.inducedAreaMeasure data] 0 := by
    have hsquare := (integral_eq_zero_iff_of_nonneg (fun point => sq_nonneg (residual.val point))
      (surface.continuous_integrable_inducedArea data (residual.property.continuous.pow 2))).mp hzeroIntegral
    filter_upwards [hsquare] with point hpoint
    change residual.val point ^ 2 = 0 at hpoint
    exact sq_eq_zero_iff.mp hpoint
  have hzero : (residual : S → ℝ) = 0 :=
    Measure.eq_of_ae_eq hzeroAE residual.property.continuous continuous_const
  intro point
  have hpoint := congrFun hzero point
  change operatorValue point - sourceFunction.val point = 0 at hpoint
  exact sub_eq_zero.mp hpoint

end

end JSPPenrose.SurfaceEnergy
