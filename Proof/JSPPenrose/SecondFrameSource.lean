import JSPPenrose.SecondFrameHessian

/-! The actual scalar loads are finite functions of the fixed-frame jet. -/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.IntrinsicFixedProfileSecondMap

noncomputable section
set_option maxHeartbeats 1100000

open Bundle FiberBundle Filter Manifold Matrix Set
open CoupledWarp
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

section Frame

variable (data : SmoothInitialData M)
  {frame : SpatialIndex → SpatialVectorField M} {neighborhood : Set M}
  (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame neighborhood)
  {point : M} (hpoint : point ∈ neighborhood)
  (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
  (hprescribed : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point)
  (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)

include hframe hpoint hprescribed hfunction

theorem frame_quadratic :
    FixedProfileJet.quadratic (data.frameGram frame point)⁻¹
        (tensorFrame frame data.secondFundamentalForm point) scale hscale
        (frameJet data frame prescribed function point) =
      quadratic data prescribed function scale hscale point := by
  obtain ⟨hnorm, hheight, hD, hflux, hweight, hcorrection⟩ :=
    frame_scalar_fields data hframe hpoint prescribed function scale hscale
  have hgradient := frame_gradient_coefficients data hframe hpoint function
  have hheightGradient := frame_gradient_coefficients data hframe hpoint
    (height data prescribed function scale hscale)
  rw [← frame_height_covector data hframe hpoint prescribed function scale hscale
    hprescribed hfunction] at hheightGradient
  have hheightPair := frame_gradient_pairing data hframe hpoint
    (height data prescribed function scale hscale) (data.gradient (height data prescribed function scale hscale))
  have hslopePair := frame_gradient_pairing data hframe hpoint function
    (data.gradient (height data prescribed function scale hscale))
  have hheightVector : (data.frameGram frame point)⁻¹ *ᵥ
      FixedProfileJet.heightCovector (data.frameGram frame point)⁻¹ scale hscale
        (frameJet data frame prescribed function point) =
      vectorFrame data frame (data.gradient (height data prescribed function scale hscale)) point :=
    hheightGradient.symm
  have hheightPairing :
      FixedProfileJet.heightCovector (data.frameGram frame point)⁻¹ scale hscale
          (frameJet data frame prescribed function point) ⬝ᵥ
        vectorFrame data frame (data.gradient (height data prescribed function scale hscale)) point =
      data.metric.inner point (data.gradient (height data prescribed function scale hscale) point)
        (data.gradient (height data prescribed function scale hscale) point) := by
    rw [frame_height_covector data hframe hpoint prescribed function scale hscale hprescribed hfunction]
    exact hheightPair.symm
  have hslopePairing :
      (fluxWeight data prescribed function scale hscale point •
        (frameJet data frame prescribed function point).2.2.1) ⬝ᵥ
          vectorFrame data frame (data.gradient (height data prescribed function scale hscale)) point =
      data.metric.inner point (slopeVector data prescribed function scale hscale point)
        (data.gradient (height data prescribed function scale hscale) point) := by
    unfold dotProduct at hslopePair
    simp only [frameJet, dotProduct, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [← hslopePair]
    simp only [slopeVector, map_smul, smul_apply, smul_eq_mul]
  dsimp only [FixedProfileJet.quadratic]
  simp only [
    frame_sum_tensor data hframe hpoint prescribed function scale hscale,
    frame_difference_tensor data hframe hpoint prescribed function scale hscale hprescribed hfunction,
    frame_slope_vector data hframe hpoint prescribed function scale hscale,
    frame_trace_value data hframe hpoint prescribed function scale hscale,
    hheight, hflux, FixedProfileJet.response, hnorm, hheightVector,
    frame_trace data hframe hpoint, frame_tensor_norm data hframe hpoint,
    hheightPairing, hslopePairing, ← frame_tensor_pairing data hframe hpoint,
    quadratic]

theorem frame_scalar_load
    (homotopy delta capillarity epsilon penaltySize : ℝ)
    (sourceWeight penaltyZero penaltyOne : M → ℝ) (penalty : ℝ → ℝ) :
    FixedProfileJet.scalarLoad (data.frameGram frame point)⁻¹
        (tensorFrame frame data.secondFundamentalForm point) scale hscale
        homotopy delta capillarity epsilon penaltySize
        (sourceWeight point) (penaltyZero point) (penaltyOne point) penalty
        (frameJet data frame prescribed function point) =
      scalarLoad data prescribed function scale hscale homotopy delta capillarity epsilon
        penaltySize sourceWeight penaltyZero penaltyOne penalty point := by
  obtain ⟨hnorm, hheight, hD, hflux, hweight, hcorrection⟩ :=
    frame_scalar_fields data hframe hpoint prescribed function scale hscale
  simp only [FixedProfileJet.scalarLoad, hnorm, hheight, hD, hweight,
    frame_quadratic data hframe hpoint prescribed function scale hscale hprescribed hfunction,
    scalarLoad]

end Frame

end

end JSPPenrose.IntrinsicFixedProfileSecondMap
