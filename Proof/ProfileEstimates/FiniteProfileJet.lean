module

public import JSPPenrose.CompactDivergence
public import WeakPenrose.CoupledProfileHeight
public import WeakPenrose.CoupledNormSquareDerivative

/-!
Finite scalar and tensor formulas for the second map in a fixed frame.
The inputs are its metric matrices, prescribed first jet and scalar second jet.
-/

@[expose] public section

namespace JSPPenrose.FixedProfileJet

noncomputable section

open CoupledWarp Matrix
open scoped BigOperators Topology

abbrev Input := ℝ × CartesianPoint × CartesianPoint × CovariantTensor

def slopeNormSq (inverseMetric : CovariantTensor) (jet : Input) : ℝ :=
  max 0 (jet.2.2.1 ⬝ᵥ (inverseMetric *ᵥ jet.2.2.1))

def gradient (inverseMetric : CovariantTensor) (jet : Input) : CartesianPoint :=
  inverseMetric *ᵥ jet.2.2.1

def height (inverseMetric : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input) : ℝ :=
  profileHeight scale hscale (jet.1, Real.sqrt (slopeNormSq inverseMetric jet))

def denominator (inverseMetric : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input) : ℝ :=
  1 + profileLapse scale (height inverseMetric scale hscale jet) ^ 2 * slopeNormSq inverseMetric jet

def response (inverseMetric : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input) : ℝ :=
  normSquareResponse (profileLapse scale) (height inverseMetric scale hscale jet) (slopeNormSq inverseMetric jet)

def fluxWeight (inverseMetric : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input) : ℝ :=
  profileLapse scale (height inverseMetric scale hscale jet) / Real.sqrt (denominator inverseMetric scale hscale jet)

def conformalWeight (inverseMetric : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input) : ℝ :=
  Real.exp (2 * height inverseMetric scale hscale jet) *
    profileLapse scale (height inverseMetric scale hscale jet) * Real.sqrt (denominator inverseMetric scale hscale jet)

def correction (inverseMetric : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input) : ℝ :=
  ((profileSlope scale (height inverseMetric scale hscale jet) + 4) /
    response inverseMetric scale hscale jet) * fluxWeight inverseMetric scale hscale jet ^ 2

def heightCovector (inverseMetric : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input) : CartesianPoint :=
  (response inverseMetric scale hscale jet)⁻¹ •
    ((4 : ℝ) • jet.2.1 - fluxWeight inverseMetric scale hscale jet ^ 2 •
      (jet.2.2.2 *ᵥ gradient inverseMetric jet))

def slopeVector (inverseMetric : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input) : CartesianPoint :=
  fluxWeight inverseMetric scale hscale jet • gradient inverseMetric jet

def sumTensor (inverseMetric tensor : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input) : CovariantTensor :=
  tensor + fluxWeight inverseMetric scale hscale jet • jet.2.2.2

def differenceTensor (inverseMetric tensor : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input) : CovariantTensor :=
  sumTensor inverseMetric tensor scale hscale jet +
    profileSlope scale (height inverseMetric scale hscale jet) •
      (vecMulVec (heightCovector inverseMetric scale hscale jet)
        (fluxWeight inverseMetric scale hscale jet • jet.2.2.1) +
      vecMulVec (fluxWeight inverseMetric scale hscale jet • jet.2.2.1)
        (heightCovector inverseMetric scale hscale jet))

def tensorTrace (inverseMetric tensor : CovariantTensor) : ℝ :=
  ∑ first, ∑ second, inverseMetric first second * tensor first second

def tensorNormSq (inverseMetric tensor : CovariantTensor) : ℝ :=
  ∑ first, ∑ second, ∑ third, ∑ fourth,
    inverseMetric first third * inverseMetric second fourth * tensor first second * tensor third fourth

def tensorPairing (tensor : CovariantTensor) (first second : CartesianPoint) : ℝ :=
  ∑ row, ∑ column, tensor row column * first row * second column

def traceValue (inverseMetric tensor : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input) : ℝ :=
  tensorTrace inverseMetric (sumTensor inverseMetric tensor scale hscale jet) -
    correction inverseMetric scale hscale jet *
      tensorPairing (sumTensor inverseMetric tensor scale hscale jet) (gradient inverseMetric jet) (gradient inverseMetric jet)

def tensorDrift (inverseMetric tensor : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input) : CartesianPoint :=
  inverseMetric *ᵥ (tensor.transpose *ᵥ slopeVector inverseMetric scale hscale jet) -
    (correction inverseMetric scale hscale jet *
      tensorPairing tensor (slopeVector inverseMetric scale hscale jet) (gradient inverseMetric jet)) •
        gradient inverseMetric jet

def vectorLoad (inverseMetric tensor : CovariantTensor) (scale : ℝ) (hscale : 0 < scale)
    (homotopy : ℝ) (jet : Input) : CartesianPoint :=
  (max (1 - homotopy) 0 * conformalWeight inverseMetric scale hscale jet) •
    tensorDrift inverseMetric tensor scale hscale jet

def weightedTensor (metric inverseMetric : CovariantTensor) (scale : ℝ) (hscale : 0 < scale)
    (jet : Input) : CovariantTensor :=
  (4 * conformalWeight inverseMetric scale hscale jet) •
    (metric - correction inverseMetric scale hscale jet • vecMulVec jet.2.2.1 jet.2.2.1)

def quadratic (inverseMetric tensor : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input) : ℝ :=
  let sum := sumTensor inverseMetric tensor scale hscale jet
  let difference := differenceTensor inverseMetric tensor scale hscale jet
  let slope := slopeVector inverseMetric scale hscale jet
  let heightGradient := inverseMetric *ᵥ heightCovector inverseMetric scale hscale jet
  let heightPairing := (fluxWeight inverseMetric scale hscale jet • jet.2.2.1) ⬝ᵥ heightGradient
  let trace := traceValue inverseMetric tensor scale hscale jet
  (tensorNormSq inverseMetric difference - tensorTrace inverseMetric difference ^ 2) / 2 +
    2 * (tensorPairing difference slope heightGradient - tensorTrace inverseMetric difference * heightPairing) +
    4 * (profileSlope scale (height inverseMetric scale hscale jet) + 1) *
      (heightCovector inverseMetric scale hscale jet ⬝ᵥ heightGradient - heightPairing ^ 2) +
    trace * (trace + ((profileSlope scale (height inverseMetric scale hscale jet) + 4) /
      response inverseMetric scale hscale jet) * tensorPairing sum slope slope +
        2 * (profileSlope scale (height inverseMetric scale hscale jet) + 1) * heightPairing)

def scalarLoad (inverseMetric tensor : CovariantTensor) (scale : ℝ) (hscale : 0 < scale)
    (homotopy delta capillarity epsilon penaltySize sourceWeight penaltyZero penaltyOne : ℝ)
    (penalty : ℝ → ℝ) (jet : Input) : ℝ :=
  min 1 (4 - homotopy) * conformalWeight inverseMetric scale hscale jet *
    (delta * quadratic inverseMetric tensor scale hscale jet + sourceWeight +
      delta * capillarity * profileLapse scale (height inverseMetric scale hscale jet) *
        slopeNormSq inverseMetric jet / Real.sqrt (denominator inverseMetric scale hscale jet) -
      penalty (scale * (height inverseMetric scale hscale jet + epsilon)) * penaltySize *
        (penaltyZero + (1 - (denominator inverseMetric scale hscale jet)⁻¹) * penaltyOne))

def boundaryLoad (inverseMetric tensor : CovariantTensor) (scale : ℝ) (hscale : 0 < scale)
    (homotopy : ℝ) (normal : CartesianPoint) (meanCurvature tangentialTrace boundaryWeight : ℝ)
    (switch : ℝ → ℝ) (jet : Input) : ℝ :=
  min 1 (4 - homotopy) * conformalWeight inverseMetric scale hscale jet *
    (1 - (1 - max (1 - homotopy) 0) * switch (height inverseMetric scale hscale jet)) *
      (-meanCurvature +
        (fluxWeight inverseMetric scale hscale jet • jet.2.2.1) ⬝ᵥ normal *
          (traceValue inverseMetric tensor scale hscale jet - tangentialTrace) -
        boundaryWeight * (denominator inverseMetric scale hscale jet)⁻¹ -
        (1 - max (1 - homotopy) 0) *
          (tensorPairing tensor (slopeVector inverseMetric scale hscale jet) normal -
            correction inverseMetric scale hscale jet *
              tensorPairing tensor (slopeVector inverseMetric scale hscale jet) (gradient inverseMetric jet) *
                (jet.2.2.1 ⬝ᵥ normal)))

theorem denominator_pos (inverseMetric : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input) :
    0 < denominator inverseMetric scale hscale jet := by
  have hr : 0 ≤ slopeNormSq inverseMetric jet := le_max_left _ _
  dsimp only [denominator]
  positivity

theorem response_pos (inverseMetric : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input) :
    0 < response inverseMetric scale hscale jet :=
  normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale) (profileLapse_monotone hscale.le)
    _ _ (le_max_left _ _)

end

end JSPPenrose.FixedProfileJet
