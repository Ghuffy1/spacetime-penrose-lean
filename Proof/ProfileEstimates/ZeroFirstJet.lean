module

public import ProfileEstimates.FiniteJetScalarCutoff

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Matrix CoupledWarp ClosedFloorEstimates

/-- The second map when the first scalar and the prepared tensor vanish.
The inverse metric and the prescribed scalar's differential are arbitrary. -/
theorem zero_first_jet_scalar_equation
    (inverseMetric : CovariantTensor) (scale : ℝ) (hscale : 0 < scale)
    (z : ℝ) (dz : CartesianPoint)
    (homotopy delta capillarity epsilon penaltySize sourceWeight penaltyZero penaltyOne : ℝ)
    (penalty : ℝ → ℝ) :
    let jet : Input := (z, dz, 0, 0)
    let η := min 1 (4 - homotopy)
    let u := Real.exp (2 * z) * profileLapse scale z
    let energy := dz ⬝ᵥ (inverseMetric *ᵥ dz)
    height inverseMetric scale hscale jet = z ∧
      vectorLoad inverseMetric 0 scale hscale homotopy jet = 0 ∧
      (∀ metric, weightedTensor metric inverseMetric scale hscale jet = (4 * u) • metric) ∧
      scalarLoad inverseMetric 0 scale hscale homotopy delta capillarity epsilon penaltySize
        sourceWeight penaltyZero penaltyOne penalty jet =
        u * (4 * (η * delta) * (profileSlope scale z + 1) * energy +
          η * (sourceWeight - penalty (scale * (z + epsilon)) * penaltySize * penaltyZero)) := by
  let jet : Input := (z, dz, 0, 0)
  have hsq : slopeNormSq inverseMetric jet = 0 := by simp [slopeNormSq, jet]
  have hz : height inverseMetric scale hscale jet = z := by
    simp [height, jet, profileHeight_zero_slope, slopeNormSq]
  have hden : denominator inverseMetric scale hscale jet = 1 := by simp [denominator, hsq]
  have hresp : response inverseMetric scale hscale jet = 4 := by simp [response, normSquareResponse, hsq]
  have hu : conformalWeight inverseMetric scale hscale jet = Real.exp (2 * z) * profileLapse scale z := by
    simp [conformalWeight, hden, hz]
  have hgrad : gradient inverseMetric jet = 0 := by simp [gradient, jet]
  have hw : slopeVector inverseMetric scale hscale jet = 0 := by simp [slopeVector, hgrad]
  have hsum : sumTensor inverseMetric 0 scale hscale jet = 0 := by simp [sumTensor, jet]
  have hdiff : differenceTensor inverseMetric 0 scale hscale jet = 0 := by
    simp [differenceTensor, hsum, show jet.2.2.1 = 0 from rfl]
  have hF : traceValue inverseMetric 0 scale hscale jet = 0 := by
    simp [traceValue, hsum, tensorTrace, tensorPairing]
  have hcov : heightCovector inverseMetric scale hscale jet = dz := by
    rw [heightCovector, hresp, hgrad]
    simp [jet, smul_smul]
  have hQ : quadratic inverseMetric 0 scale hscale jet =
      4 * (profileSlope scale z + 1) * (dz ⬝ᵥ (inverseMetric *ᵥ dz)) := by
    simp [quadratic, hdiff, hF, hcov, hw, hz, show jet.2.2.1 = 0 from rfl,
      tensorTrace, tensorNormSq, tensorPairing]
  refine ⟨hz, ?_, ?_, ?_⟩
  · simp [vectorLoad, tensorDrift, tensorPairing]
  · intro metric
    change weightedTensor metric inverseMetric scale hscale jet = _
    simp [weightedTensor, hu, show jet.2.2.1 = 0 from rfl]
  · change scalarLoad inverseMetric 0 scale hscale homotopy delta capillarity epsilon penaltySize
      sourceWeight penaltyZero penaltyOne penalty jet = _
    simp only [scalarLoad, hu, hz, hQ, hsq, hden, mul_zero, zero_div, add_zero, inv_one,
      sub_self, zero_mul]
    ring

end JSPPenrose.FixedProfileJet
