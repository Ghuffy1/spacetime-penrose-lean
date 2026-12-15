import JSPPenrose.SurfaceEnergySpace
import JSPPenrose.StabilityGreenIdentity

/-!
The intrinsic surface H1 completion has no nonzero element with zero
L2 value. The proof uses the actual Green identity and smooth density.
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

local instance surfaceValueInjectiveAmbientMeasurableSpace : MeasurableSpace M := borel M
local instance surfaceValueInjectiveAmbientBorelSpace : BorelSpace M := ⟨rfl⟩
local instance surfaceValueInjectiveSurfaceMeasurableSpace : MeasurableSpace S := borel S
local instance surfaceValueInjectiveSurfaceBorelSpace : BorelSpace S := ⟨rfl⟩

def shiftedLaplacianGenerator (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : EnergyGenerator surface data) : EnergyGenerator surface data :=
  (⟨fun point => (EnergyGenerator.toSmooth surface data function : S → ℝ) point -
      surface.surfaceLaplacian data (EnergyGenerator.toSmooth surface data function) point,
    (EnergyGenerator.toSmooth surface data function).property.sub
      (fun point => surface.surfaceLaplacian_smoothAt data
        ((EnergyGenerator.toSmooth surface data function).property.contMDiffAt (x := point)))⟩ : smoothFunctions S)

theorem generator_inner_eq_value_shiftedLaplacian (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (first second : EnergyGenerator surface data) :
    inner ℝ first second = inner ℝ (EnergyGenerator.valueLp surface data first)
      (EnergyGenerator.valueLp surface data (shiftedLaplacianGenerator surface data second)) := by
  let firstFunction := EnergyGenerator.toSmooth surface data first
  let secondFunction := EnergyGenerator.toSmooth surface data second
  have hgreen := surface.integral_surface_gradient_pairing data secondFunction firstFunction
    secondFunction.property firstFunction.property
  have hvalue := surface.continuous_integrable_inducedArea data
    (firstFunction.property.continuous.mul secondFunction.property.continuous)
  have hlaplacian : Continuous (surface.surfaceLaplacian data secondFunction) :=
    (show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceLaplacian data secondFunction) from
      fun point => surface.surfaceLaplacian_smoothAt data
        (secondFunction.property.contMDiffAt (x := point))).continuous
  have hproduct := surface.continuous_integrable_inducedArea data
    (firstFunction.property.continuous.mul hlaplacian)
  change energyPairing surface data firstFunction secondFunction = _
  rw [energyPairing]
  dsimp only [energyDensity]
  change Integrable (fun point => (firstFunction : S → ℝ) point * (secondFunction : S → ℝ) point)
    (surface.inducedAreaMeasure data) at hvalue
  rw [integral_add hvalue (gradientPairing_integrable surface data firstFunction secondFunction)]
  change (∫ point, (firstFunction : S → ℝ) point * (secondFunction : S → ℝ) point ∂surface.inducedAreaMeasure data) +
    (∫ point, surface.inducedMetric data point (surface.surfaceGradient data (firstFunction : S → ℝ) point)
      (surface.surfaceGradient data (secondFunction : S → ℝ) point) ∂surface.inducedAreaMeasure data) = _
  rw [hgreen, EnergyGenerator.valueLp, EnergyGenerator.valueLp, EllipticPdes.H1Graph.inner_toLp_toLp]
  simp only [EnergyGenerator.toSmooth, shiftedLaplacianGenerator, Real.inner_apply, ← sub_eq_add_neg]
  change (∫ point, (firstFunction : S → ℝ) point * (secondFunction : S → ℝ) point ∂surface.inducedAreaMeasure data) -
      (∫ point, (firstFunction : S → ℝ) point * surface.surfaceLaplacian data (secondFunction : S → ℝ) point
        ∂surface.inducedAreaMeasure data) =
    ∫ point, (firstFunction : S → ℝ) point * ((secondFunction : S → ℝ) point -
      surface.surfaceLaplacian data (secondFunction : S → ℝ) point) ∂surface.inducedAreaMeasure data
  simp_rw [mul_sub]
  exact (integral_sub hvalue hproduct).symm

theorem H1.inner_generator_eq_value_shiftedLaplacian (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (value : H1 surface data) (test : EnergyGenerator surface data) :
    inner ℝ value (test : H1 surface data) =
      inner ℝ (H1.valueMap surface data value)
        (EnergyGenerator.valueLp surface data (shiftedLaplacianGenerator surface data test)) := by
  refine UniformSpace.Completion.induction_on value ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro generator
    rw [UniformSpace.Completion.inner_coe, H1.valueMap_coe]
    exact generator_inner_eq_value_shiftedLaplacian surface data generator test

theorem H1.eq_zero_of_valueMap_eq_zero (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (value : H1 surface data)
    (hzero : H1.valueMap surface data value = 0) : value = 0 := by
  have htest (test : EnergyGenerator surface data) : inner ℝ value (test : H1 surface data) = 0 := by
    rw [H1.inner_generator_eq_value_shiftedLaplacian surface data value test, hzero, inner_zero_left]
  have hall (test : H1 surface data) : inner ℝ value test = 0 := by
    refine UniformSpace.Completion.induction_on test ?_ htest
    exact isClosed_eq (by fun_prop) continuous_const
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hall value)

theorem H1.valueMap_injective (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    Function.Injective (H1.valueMap surface data) := by
  intro first second hequal
  apply sub_eq_zero.mp
  apply H1.eq_zero_of_valueMap_eq_zero surface data (first - second)
  rw [map_sub, hequal, sub_self]

end

end JSPPenrose.SurfaceEnergy
