module

public import JSPPenrose.IntrinsicSmoothComposition
public import JSPPenrose.BoundedScalarLpMultiplier

/-!
The completed smooth composition has the actual gradient-magnitude
chain rule. The multiplier is jointly continuous in the value class and
the gradient-magnitude class. The identity follows on the dense smooth
generators and passes to the intrinsic completion by continuity.

The same argument applies to the difference of two smooth scalar
functions and identifies the gradient magnitude of their composed
difference. These identities supply the completed chain expressions
needed for smooth truncation approximations.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicSmoothChainMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicSmoothChainBorelSpace : BorelSpace M := ⟨rfl⟩

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))

theorem gradientMagnitude_smoothComposition
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (function : IntrinsicH1 data domain hcompact) :
    gradientMagnitude data hcompact (smoothComposition data hcompact scalar hscalar hzero function) =
      BoundedScalarLpMultiplier.multiply (fun value => |deriv scalar value|)
        (hscalar.continuous_deriv (by simp)).abs bound
        (fun value => by simpa only [abs_abs] using hbound value)
        (valueMap data hcompact function) (gradientMagnitude data hcompact function) := by
  have hcomposition := smoothComposition_continuous data hcompact scalar hscalar hzero
    bound hboundNonnegative hbound
  have hmultiplier := BoundedScalarLpMultiplier.continuous_multiply
    (measure := data.volume) (fun value => |deriv scalar value|)
    (hscalar.continuous_deriv (by simp)).abs bound hboundNonnegative
    (fun value => by simpa only [abs_abs] using hbound value)
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · exact isClosed_eq ((gradientMagnitude_continuous data hcompact).comp hcomposition)
      (hmultiplier.comp ((valueMap data hcompact).continuous.prodMk
        (gradientMagnitude_continuous data hcompact)))
  · intro generator
    rw [smoothComposition_coe data hcompact scalar hscalar hzero
      bound hboundNonnegative hbound generator,
      gradientMagnitude_coe, valueMap_coe, gradientMagnitude_coe]
    apply Lp.ext
    filter_upwards [EnergyGenerator.gradientSizeLp_ae data hcompact
      (EnergyGenerator.smoothComposition data hcompact scalar hscalar hzero generator),
      BoundedScalarLpMultiplier.multiply_ae (fun value => |deriv scalar value|)
        (hscalar.continuous_deriv (by simp)).abs bound
        (fun value => by simpa only [abs_abs] using hbound value)
        (EnergyGenerator.valueLp data hcompact generator)
        (EnergyGenerator.gradientSizeLp data hcompact generator),
      EnergyGenerator.valueLp_ae data hcompact generator,
      EnergyGenerator.gradientSizeLp_ae data hcompact generator]
      with point hgradient hproduct hvalue hsize
    rw [hgradient, hproduct, hvalue, hsize]
    exact EnergyGenerator.smoothComposition_gradientSize data hcompact scalar hscalar hzero
      generator point

theorem gradientMagnitude_smoothComposition_ae
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (function : IntrinsicH1 data domain hcompact) :
    (gradientMagnitude data hcompact
      (smoothComposition data hcompact scalar hscalar hzero function) : M → ℝ)
      =ᵐ[data.volume] fun point =>
        |deriv scalar (valueMap data hcompact function point)| *
          gradientMagnitude data hcompact function point := by
  rw [gradientMagnitude_smoothComposition data hcompact scalar hscalar hzero
    bound hboundNonnegative hbound function]
  exact BoundedScalarLpMultiplier.multiply_ae (fun value => |deriv scalar value|)
    (hscalar.continuous_deriv (by simp)).abs bound
    (fun value => by simpa only [abs_abs] using hbound value)
    (valueMap data hcompact function) (gradientMagnitude data hcompact function)

theorem smoothComposition_sub_eq
    (first second : ℝ → ℝ) (hfirst : ContDiff ℝ ∞ first) (hsecond : ContDiff ℝ ∞ second)
    (hfirstZero : first 0 = 0) (hsecondZero : second 0 = 0)
    (firstBound secondBound : ℝ) (hfirstNonnegative : 0 ≤ firstBound)
    (hsecondNonnegative : 0 ≤ secondBound)
    (hfirstBound : ∀ value, |deriv first value| ≤ firstBound)
    (hsecondBound : ∀ value, |deriv second value| ≤ secondBound)
    (function : IntrinsicH1 data domain hcompact) :
    smoothComposition data hcompact first hfirst hfirstZero function -
        smoothComposition data hcompact second hsecond hsecondZero function =
      smoothComposition data hcompact (fun value => first value - second value)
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
  have hfirstContinuous := smoothComposition_continuous data hcompact first hfirst hfirstZero
    firstBound hfirstNonnegative hfirstBound
  have hsecondContinuous := smoothComposition_continuous data hcompact second hsecond hsecondZero
    secondBound hsecondNonnegative hsecondBound
  have hdifferenceContinuous := smoothComposition_continuous data hcompact
    (fun value => first value - second value) (hfirst.sub hsecond)
    (by rw [hfirstZero, hsecondZero, sub_self])
    (firstBound + secondBound) (add_nonneg hfirstNonnegative hsecondNonnegative) hbound
  refine UniformSpace.Completion.induction_on function
    (isClosed_eq (hfirstContinuous.sub hsecondContinuous) hdifferenceContinuous) ?_
  intro generator
  rw [smoothComposition_coe data hcompact first hfirst hfirstZero
    firstBound hfirstNonnegative hfirstBound generator,
    smoothComposition_coe data hcompact second hsecond hsecondZero
      secondBound hsecondNonnegative hsecondBound generator,
    smoothComposition_coe data hcompact (fun value => first value - second value)
      (hfirst.sub hsecond) (by rw [hfirstZero, hsecondZero, sub_self])
      (firstBound + secondBound) (add_nonneg hfirstNonnegative hsecondNonnegative) hbound generator,
    ← UniformSpace.Completion.coe_sub]
  apply congrArg (fun value : EnergyGenerator data domain hcompact =>
    (value : IntrinsicH1 data domain hcompact))
  apply Subtype.ext
  funext point
  rfl

theorem gradientMagnitude_smoothComposition_sub_ae
    (first second : ℝ → ℝ) (hfirst : ContDiff ℝ ∞ first) (hsecond : ContDiff ℝ ∞ second)
    (hfirstZero : first 0 = 0) (hsecondZero : second 0 = 0)
    (firstBound secondBound : ℝ) (hfirstNonnegative : 0 ≤ firstBound)
    (hsecondNonnegative : 0 ≤ secondBound)
    (hfirstBound : ∀ value, |deriv first value| ≤ firstBound)
    (hsecondBound : ∀ value, |deriv second value| ≤ secondBound)
    (function : IntrinsicH1 data domain hcompact) :
    (gradientMagnitude data hcompact
      (smoothComposition data hcompact first hfirst hfirstZero function -
        smoothComposition data hcompact second hsecond hsecondZero function) : M → ℝ)
      =ᵐ[data.volume] fun point =>
        |deriv first (valueMap data hcompact function point) -
          deriv second (valueMap data hcompact function point)| *
            gradientMagnitude data hcompact function point := by
  have hderivative : ∀ value, deriv (fun value => first value - second value) value =
      deriv first value - deriv second value := fun value =>
    deriv_sub (hfirst.differentiable (by simp) value)
      (hsecond.differentiable (by simp) value)
  have hbound : ∀ value, |deriv (fun value => first value - second value) value| ≤
      firstBound + secondBound := by
    intro value
    rw [hderivative]
    exact (abs_sub _ _).trans (add_le_add (hfirstBound value) (hsecondBound value))
  rw [smoothComposition_sub_eq data hcompact first second hfirst hsecond hfirstZero hsecondZero
    firstBound secondBound hfirstNonnegative hsecondNonnegative hfirstBound hsecondBound function]
  have h := gradientMagnitude_smoothComposition_ae data hcompact
    (fun value => first value - second value) (hfirst.sub hsecond)
    (by rw [hfirstZero, hsecondZero, sub_self])
    (firstBound + secondBound) (add_nonneg hfirstNonnegative hsecondNonnegative) hbound function
  simpa only [hderivative] using h

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
