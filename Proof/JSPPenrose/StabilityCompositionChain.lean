import JSPPenrose.StabilitySmoothComposition
import JSPPenrose.BoundedScalarLpMultiplier

/-!
The smooth scalar chain rule for the gradient magnitude on the actual
surface H1 completion, including differences of two compositions.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy.H1

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance stabilityCompositionChainInstance0 : MeasurableSpace M := borel M
local instance stabilityCompositionChainInstance1 : BorelSpace M := ⟨rfl⟩
local instance stabilityCompositionChainInstance2 : MeasurableSpace S := borel S
local instance stabilityCompositionChainInstance3 : BorelSpace S := ⟨rfl⟩

variable (surface : EmbeddedSurface M S) (data : SmoothInitialData M)

set_option maxHeartbeats 1300000 in
theorem gradientMagnitude_smoothComposition
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (function : H1 surface data) :
    gradientMagnitude surface data (smoothComposition surface data scalar hscalar hzero function) =
      BoundedScalarLpMultiplier.multiply (fun value => |deriv scalar value|)
        (hscalar.continuous_deriv (by simp)).abs bound
        (fun value => by simpa only [abs_abs] using hbound value)
        (valueMap surface data function) (gradientMagnitude surface data function) := by
  have hcomposition := smoothComposition_continuous surface data scalar hscalar hzero
    bound hboundNonnegative hbound
  have hmultiplier := BoundedScalarLpMultiplier.continuous_multiply
    (measure := surface.inducedAreaMeasure data) (fun value => |deriv scalar value|)
    (hscalar.continuous_deriv (by simp)).abs bound hboundNonnegative
    (fun value => by simpa only [abs_abs] using hbound value)
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · have hcl := isClosed_eq ((gradientMagnitude_continuous surface data).comp hcomposition)
      (hmultiplier.comp ((valueMap surface data).continuous.prodMk
        (gradientMagnitude_continuous surface data)))
    exact hcl
  · intro generator
    rw [smoothComposition_coe surface data scalar hscalar hzero
      bound hboundNonnegative hbound generator,
      gradientMagnitude_coe, valueMap_coe, gradientMagnitude_coe]
    apply Lp.ext
    filter_upwards [EnergyGenerator.gradientSizeLp_ae surface data
      (EnergyGenerator.smoothComposition surface data scalar hscalar hzero generator),
      BoundedScalarLpMultiplier.multiply_ae (fun value => |deriv scalar value|)
        (hscalar.continuous_deriv (by simp)).abs bound
        (fun value => by simpa only [abs_abs] using hbound value)
        (EnergyGenerator.valueLp surface data generator)
        (EnergyGenerator.gradientSizeLp surface data generator),
      EnergyGenerator.valueLp_ae surface data generator,
      EnergyGenerator.gradientSizeLp_ae surface data generator]
      with point hgradient hproduct hvalue hsize
    rw [hgradient, hproduct, hvalue, hsize]
    exact EnergyGenerator.smoothComposition_gradientSize surface data scalar hscalar hzero
      generator point

set_option maxHeartbeats 1300000 in
theorem gradientMagnitude_smoothComposition_ae
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (function : H1 surface data) :
    (gradientMagnitude surface data
      (smoothComposition surface data scalar hscalar hzero function) : S → ℝ)
      =ᵐ[surface.inducedAreaMeasure data] fun point =>
        |deriv scalar (valueMap surface data function point)| *
          gradientMagnitude surface data function point := by
  rw [gradientMagnitude_smoothComposition surface data scalar hscalar hzero
    bound hboundNonnegative hbound function]
  exact BoundedScalarLpMultiplier.multiply_ae (fun value => |deriv scalar value|)
    (hscalar.continuous_deriv (by simp)).abs bound
    (fun value => by simpa only [abs_abs] using hbound value)
    (valueMap surface data function) (gradientMagnitude surface data function)

theorem smoothComposition_sub_eq
    (first second : ℝ → ℝ) (hfirst : ContDiff ℝ ∞ first) (hsecond : ContDiff ℝ ∞ second)
    (hfirstZero : first 0 = 0) (hsecondZero : second 0 = 0)
    (firstBound secondBound : ℝ) (hfirstNonnegative : 0 ≤ firstBound)
    (hsecondNonnegative : 0 ≤ secondBound)
    (hfirstBound : ∀ value, |deriv first value| ≤ firstBound)
    (hsecondBound : ∀ value, |deriv second value| ≤ secondBound)
    (function : H1 surface data) :
    smoothComposition surface data first hfirst hfirstZero function -
        smoothComposition surface data second hsecond hsecondZero function =
      smoothComposition surface data (fun value => first value - second value)
        (hfirst.sub hsecond) (by rw [hfirstZero, hsecondZero, sub_self]) function := by
  have hderivative : ∀ value, deriv (fun value => first value - second value) value =
      deriv first value - deriv second value := fun value =>
    deriv_sub (hfirst.differentiable (by simp) value)
      (hsecond.differentiable (by simp) value)
  have hbound : ∀ value, |deriv (fun value => first value - second value) value| ≤
      firstBound + secondBound := by
    intro value
    rw [hderivative]
    exact (abs_sub _ _).trans (add_le_add (hfirstBound value) (hsecondBound value))
  have hfirstContinuous := smoothComposition_continuous surface data first hfirst hfirstZero
    firstBound hfirstNonnegative hfirstBound
  have hsecondContinuous := smoothComposition_continuous surface data second hsecond hsecondZero
    secondBound hsecondNonnegative hsecondBound
  have hdifferenceContinuous := smoothComposition_continuous surface data
    (fun value => first value - second value) (hfirst.sub hsecond)
    (by rw [hfirstZero, hsecondZero, sub_self])
    (firstBound + secondBound) (add_nonneg hfirstNonnegative hsecondNonnegative) hbound
  refine UniformSpace.Completion.induction_on function
    (isClosed_eq (hfirstContinuous.sub hsecondContinuous) hdifferenceContinuous) ?_
  intro generator
  rw [smoothComposition_coe surface data first hfirst hfirstZero
    firstBound hfirstNonnegative hfirstBound generator,
    smoothComposition_coe surface data second hsecond hsecondZero
      secondBound hsecondNonnegative hsecondBound generator,
    smoothComposition_coe surface data (fun value => first value - second value)
      (hfirst.sub hsecond) (by rw [hfirstZero, hsecondZero, sub_self])
      (firstBound + secondBound) (add_nonneg hfirstNonnegative hsecondNonnegative) hbound generator,
    ← UniformSpace.Completion.coe_sub]
  apply congrArg (fun value : EnergyGenerator surface data =>
    (value : H1 surface data))
  apply Subtype.ext
  funext point
  rfl

set_option maxHeartbeats 1300000 in
theorem gradientMagnitude_smoothComposition_sub_ae
    (first second : ℝ → ℝ) (hfirst : ContDiff ℝ ∞ first) (hsecond : ContDiff ℝ ∞ second)
    (hfirstZero : first 0 = 0) (hsecondZero : second 0 = 0)
    (firstBound secondBound : ℝ) (hfirstNonnegative : 0 ≤ firstBound)
    (hsecondNonnegative : 0 ≤ secondBound)
    (hfirstBound : ∀ value, |deriv first value| ≤ firstBound)
    (hsecondBound : ∀ value, |deriv second value| ≤ secondBound)
    (function : H1 surface data) :
    (gradientMagnitude surface data
      (smoothComposition surface data first hfirst hfirstZero function -
        smoothComposition surface data second hsecond hsecondZero function) : S → ℝ)
      =ᵐ[surface.inducedAreaMeasure data] fun point =>
        |deriv first (valueMap surface data function point) -
          deriv second (valueMap surface data function point)| *
            gradientMagnitude surface data function point := by
  have hderivative : ∀ value, deriv (fun value => first value - second value) value =
      deriv first value - deriv second value := fun value =>
    deriv_sub (hfirst.differentiable (by simp) value)
      (hsecond.differentiable (by simp) value)
  have hbound : ∀ value, |deriv (fun value => first value - second value) value| ≤
      firstBound + secondBound := by
    intro value
    rw [hderivative]
    exact (abs_sub _ _).trans (add_le_add (hfirstBound value) (hsecondBound value))
  rw [smoothComposition_sub_eq surface data first second hfirst hsecond hfirstZero hsecondZero
    firstBound secondBound hfirstNonnegative hsecondNonnegative hfirstBound hsecondBound function]
  have h := gradientMagnitude_smoothComposition_ae surface data
    (fun value => first value - second value) (hfirst.sub hsecond)
    (by rw [hfirstZero, hsecondZero, sub_self])
    (firstBound + secondBound) (add_nonneg hfirstNonnegative hsecondNonnegative) hbound function
  simpa only [hderivative] using h


end

end JSPPenrose.SurfaceEnergy.H1
