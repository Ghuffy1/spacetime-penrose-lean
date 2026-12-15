import JSPPenrose.StabilityCompositionChain

/-!
Testing the actual completed surface scalar against its smooth
composition gives the weighted metric gradient energy.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section
set_option maxHeartbeats 1000000

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance stabilityCompositionPairingInstance0 : MeasurableSpace M := borel M
local instance stabilityCompositionPairingInstance1 : BorelSpace M := ⟨rfl⟩
local instance stabilityCompositionPairingInstance2 : MeasurableSpace S := borel S
local instance stabilityCompositionPairingInstance3 : BorelSpace S := ⟨rfl⟩

namespace EnergyGenerator

theorem dirichletForm_smoothComposition
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (function : EnergyGenerator surface data) :
    H1.dirichletForm surface data (function : H1 surface data)
      (smoothComposition surface data scalar hscalar hzero function) =
      ∫ point, deriv scalar ((toSmooth surface data function : S → ℝ) point) *
        gradientSize surface data function point ^ 2 ∂surface.inducedAreaMeasure data := by
  rw [H1.dirichletForm_coe]
  apply integral_congr_ae
  exact Eventually.of_forall fun point => by
    change surface.inducedMetric data point (surface.surfaceGradient data (toSmooth surface data function) point)
      (surface.surfaceGradient data (toSmooth surface data
        (smoothComposition surface data scalar hscalar hzero function)) point) = _
    rw [smoothComposition_gradient]
    simp only [map_smul, smul_eq_mul, gradientSize_sq]
    rfl

end EnergyGenerator

namespace H1

theorem dirichletForm_smoothComposition
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value, |deriv scalar value| ≤ bound)
    (function : H1 surface data) :
    dirichletForm surface data function (smoothComposition surface data scalar hscalar hzero function) =
      inner ℝ (gradientMagnitude surface data function)
        (BoundedScalarLpMultiplier.multiply (deriv scalar) (hscalar.continuous_deriv (by simp))
          bound hbound (valueMap surface data function) (gradientMagnitude surface data function)) := by
  let multiplier := fun value : H1 surface data =>
    BoundedScalarLpMultiplier.multiply (deriv scalar) (hscalar.continuous_deriv (by simp))
      bound hbound (valueMap surface data value) (gradientMagnitude surface data value)
  have hmul :=
    (BoundedScalarLpMultiplier.continuous_multiply (measure := surface.inducedAreaMeasure data) (deriv scalar)
      (hscalar.continuous_deriv (by simp)) bound hboundNonnegative hbound).comp
        ((valueMap surface data).continuous.prodMk (gradientMagnitude_continuous surface data))
  have hmultiplier : Continuous multiplier := hmul
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · apply isClosed_eq
    · exact ((dirichletForm surface data).continuous.comp continuous_id).clm_apply
        (smoothComposition_continuous surface data scalar hscalar hzero
          bound hboundNonnegative hbound)
    · exact (gradientMagnitude_continuous surface data).inner hmultiplier
  · intro generator
    rw [smoothComposition_coe surface data scalar hscalar hzero bound hboundNonnegative hbound,
      EnergyGenerator.dirichletForm_smoothComposition, gradientMagnitude_coe, valueMap_coe, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [EnergyGenerator.gradientSizeLp_ae surface data generator,
      BoundedScalarLpMultiplier.multiply_ae (deriv scalar) (hscalar.continuous_deriv (by simp))
        bound hbound (valueMap surface data generator) (gradientMagnitude surface data generator),
      EnergyGenerator.valueLp_ae surface data generator]
      with point hgradient hproduct hvalue
    rw [valueMap_coe, gradientMagnitude_coe] at hproduct
    rw [Real.inner_apply, hgradient, hproduct, hgradient, hvalue]
    ring

theorem dirichletForm_smoothComposition_eq_integral
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value, |deriv scalar value| ≤ bound)
    (function : H1 surface data) :
    dirichletForm surface data function (smoothComposition surface data scalar hscalar hzero function) =
      ∫ point, deriv scalar (valueMap surface data function point) *
        gradientMagnitude surface data function point ^ 2 ∂surface.inducedAreaMeasure data := by
  rw [dirichletForm_smoothComposition surface data scalar hscalar hzero
    bound hboundNonnegative hbound, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [BoundedScalarLpMultiplier.multiply_ae (deriv scalar)
    (hscalar.continuous_deriv (by simp)) bound hbound
    (valueMap surface data function) (gradientMagnitude surface data function)] with point hpoint
  rw [Real.inner_apply, hpoint]
  ring

end H1


end

end JSPPenrose.SurfaceEnergy
