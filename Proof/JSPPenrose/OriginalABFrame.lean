module

public import JSPPenrose.OriginalABPairing

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.IntrinsicFixedProfileSecondMap

noncomputable section

open Bundle FiberBundle Filter Manifold Matrix Set
open CoupledWarp
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def frameJet (data : SmoothInitialData M) (frame : SpatialIndex → SpatialVectorField M)
    (prescribed function : M → ℝ) (point : M) : FixedProfileJet.Input :=
  (prescribed point,
    (fun index => mvfderiv (I := 𝓡∂ 3) prescribed point (frame index point)),
    (fun index => mvfderiv (I := 𝓡∂ 3) function point (frame index point)),
    (fun first second => data.hessianTensor function point (frame first point) (frame second point)))

def tensorFrame (frame : SpatialIndex → SpatialVectorField M)
    (tensor : IntrinsicTensorField M) (point : M) : CovariantTensor :=
  fun first second => tensor point (frame first point) (frame second point)

def vectorFrame (data : SmoothInitialData M) (frame : SpatialIndex → SpatialVectorField M)
    (field : SpatialVectorField M) (point : M) : CartesianPoint :=
  fun index => data.frameCoefficient frame point index (field point)

section Frame

variable (data : SmoothInitialData M)
  {frame : SpatialIndex → SpatialVectorField M} {neighborhood : Set M}
  (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame neighborhood)
  {point : M} (hpoint : point ∈ neighborhood)

include hframe hpoint

theorem frame_vector_expansion (field : SpatialVectorField M) :
    field point = ∑ index, vectorFrame data frame field point index • frame index point := by
  rw [hframe.coeff_sum_eq field hpoint]
  apply Finset.sum_congr rfl
  intro index _
  rw [vectorFrame, data.frameCoefficient_apply_eq hframe hpoint]

theorem frame_gradient_coefficients (function : M → ℝ) :
    vectorFrame data frame (data.gradient function) point =
      (data.frameGram frame point)⁻¹ *ᵥ
        (fun index => mvfderiv (I := 𝓡∂ 3) function point (frame index point)) := by
  have h := data.frameCoefficients_eq_inverse_gram hframe hpoint (data.gradient function)
  funext index
  rw [vectorFrame, data.frameCoefficient_apply_eq hframe hpoint]
  simpa only [data.gradient_pairing] using congrFun h index

theorem frame_tensor_pairing (tensor : IntrinsicTensorField M)
    (first second : SpatialVectorField M) :
    tensor point (first point) (second point) =
      FixedProfileJet.tensorPairing (tensorFrame frame tensor point)
        (vectorFrame data frame first point) (vectorFrame data frame second point) := by
  rw [frame_vector_expansion data hframe hpoint first,
    frame_vector_expansion data hframe hpoint second]
  simp only [FixedProfileJet.tensorPairing, tensorFrame, map_sum, map_smul,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro column _
  ring

theorem frame_pairing_vector (tensor : IntrinsicTensorField M) (first : SpatialVectorField M) :
    (fun index => tensor point (first point) (frame index point)) =
      (tensorFrame frame tensor point).transpose *ᵥ vectorFrame data frame first point := by
  funext index
  rw [frame_vector_expansion data hframe hpoint first]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, tensorFrame]
  apply Finset.sum_congr rfl
  intro row _
  ring

theorem frame_gradient_pairing (function : M → ℝ) (field : SpatialVectorField M) :
    data.metric.inner point (data.gradient function point) (field point) =
      (fun index => mvfderiv (I := 𝓡∂ 3) function point (frame index point)) ⬝ᵥ
        vectorFrame data frame field point := by
  rw [data.gradient_pairing, frame_vector_expansion data hframe hpoint field]
  simp only [map_sum, map_smul, smul_eq_mul]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro index _
  ring

theorem frame_normSq (function : M → ℝ) :
    slopeNormSq data function point =
      (fun index => mvfderiv (I := 𝓡∂ 3) function point (frame index point)) ⬝ᵥ
        ((data.frameGram frame point)⁻¹ *ᵥ
          (fun index => mvfderiv (I := 𝓡∂ 3) function point (frame index point))) := by
  have h := frame_gradient_pairing data hframe hpoint function (data.gradient function)
  rwa [frame_gradient_coefficients data hframe hpoint function] at h

theorem frame_scalar_fields (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale) :
    FixedProfileJet.slopeNormSq (data.frameGram frame point)⁻¹
        (frameJet data frame prescribed function point) = slopeNormSq data function point ∧
    FixedProfileJet.height (data.frameGram frame point)⁻¹ scale hscale
        (frameJet data frame prescribed function point) = height data prescribed function scale hscale point ∧
    FixedProfileJet.denominator (data.frameGram frame point)⁻¹ scale hscale
        (frameJet data frame prescribed function point) = denominator data prescribed function scale hscale point ∧
    FixedProfileJet.fluxWeight (data.frameGram frame point)⁻¹ scale hscale
        (frameJet data frame prescribed function point) = fluxWeight data prescribed function scale hscale point ∧
    FixedProfileJet.conformalWeight (data.frameGram frame point)⁻¹ scale hscale
        (frameJet data frame prescribed function point) = conformalWeight data prescribed function scale hscale point ∧
    FixedProfileJet.correction (data.frameGram frame point)⁻¹ scale hscale
        (frameJet data frame prescribed function point) = correction data prescribed function scale hscale point := by
  have hnorm : FixedProfileJet.slopeNormSq (data.frameGram frame point)⁻¹
      (frameJet data frame prescribed function point) = slopeNormSq data function point := by
    rw [FixedProfileJet.slopeNormSq, frameJet, ← frame_normSq data hframe hpoint function]
    exact max_eq_right (slopeNormSq_nonneg data function point)
  have hheight : FixedProfileJet.height (data.frameGram frame point)⁻¹ scale hscale
      (frameJet data frame prescribed function point) = height data prescribed function scale hscale point := by
    unfold FixedProfileJet.height
    rw [hnorm]
    rfl
  refine ⟨hnorm, hheight, ?_, ?_, ?_, ?_⟩
  · simp only [FixedProfileJet.denominator, hnorm, hheight, denominator]
  · simp only [FixedProfileJet.fluxWeight, FixedProfileJet.denominator, hnorm, hheight,
      fluxWeight, normSquareFluxWeight]
  · simp only [FixedProfileJet.conformalWeight, FixedProfileJet.denominator, hnorm, hheight,
      conformalWeight, denominator]
  · simp only [FixedProfileJet.correction, FixedProfileJet.response, FixedProfileJet.fluxWeight,
      FixedProfileJet.denominator, hnorm, hheight, correction, normSquareFluxWeight]

theorem frame_weighted_tensor (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (first second : SpatialIndex) :
    FixedProfileJet.weightedTensor (data.frameGram frame point) (data.frameGram frame point)⁻¹
        scale hscale (frameJet data frame prescribed function point) first second =
      4 * conformalWeight data prescribed function scale hscale point *
        principalTensor data prescribed function scale hscale point (frame first point) (frame second point) := by
  obtain ⟨hnorm, hheight, hD, hflux, hweight, hcorrection⟩ :=
    frame_scalar_fields data hframe hpoint prescribed function scale hscale
  unfold FixedProfileJet.weightedTensor
  rw [hweight, hcorrection]
  simp only [Matrix.smul_apply,
    Matrix.sub_apply, Matrix.vecMulVec_apply, frameJet, SmoothInitialData.frameGram,
    principalTensor_apply, smul_eq_mul]
  ring

theorem frame_slope_vector (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale) :
    FixedProfileJet.slopeVector (data.frameGram frame point)⁻¹ scale hscale
        (frameJet data frame prescribed function point) =
      vectorFrame data frame (slopeVector data prescribed function scale hscale) point := by
  obtain ⟨hnorm, hheight, hD, hflux, hweight, hcorrection⟩ :=
    frame_scalar_fields data hframe hpoint prescribed function scale hscale
  rw [FixedProfileJet.slopeVector, hflux]
  funext index
  simp only [vectorFrame, slopeVector, map_smul, FixedProfileJet.gradient,
    frameJet, Pi.smul_apply, smul_eq_mul]
  exact congrArg (fun value => fluxWeight data prescribed function scale hscale point * value)
    (congrFun (frame_gradient_coefficients data hframe hpoint function).symm index)

theorem frame_tensor_drift (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale) :
    FixedProfileJet.tensorDrift (data.frameGram frame point)⁻¹
        (tensorFrame frame data.secondFundamentalForm point) scale hscale
        (frameJet data frame prescribed function point) =
      vectorFrame data frame (tensorDrift data prescribed function scale hscale) point := by
  obtain ⟨hnorm, hheight, hD, hflux, hweight, hcorrection⟩ :=
    frame_scalar_fields data hframe hpoint prescribed function scale hscale
  have hpairing := frame_tensor_pairing data hframe hpoint data.secondFundamentalForm
    (slopeVector data prescribed function scale hscale) (data.gradient function)
  have hcolumns := frame_pairing_vector data hframe hpoint data.secondFundamentalForm
    (slopeVector data prescribed function scale hscale)
  have hcoeff := data.frameCoefficients_eq_inverse_gram hframe hpoint
    (tensorDrift data prescribed function scale hscale)
  have hcoefficients : vectorFrame data frame (tensorDrift data prescribed function scale hscale) point =
      (data.frameGram frame point)⁻¹ *ᵥ
        (fun index => data.metric.inner point (tensorDrift data prescribed function scale hscale point)
          (frame index point)) := by
    funext index
    rw [vectorFrame, data.frameCoefficient_apply_eq hframe hpoint]
    exact congrFun hcoeff index
  have hpairingVector :
      (fun index => data.metric.inner point (tensorDrift data prescribed function scale hscale point)
        (frame index point)) =
      (fun index => data.secondFundamentalForm point (slopeVector data prescribed function scale hscale point)
        (frame index point)) -
      (correction data prescribed function scale hscale point *
        data.secondFundamentalForm point (slopeVector data prescribed function scale hscale point)
          (data.gradient function point)) •
        (fun index => mvfderiv (I := 𝓡∂ 3) function point (frame index point)) := by
    funext index
    simp only [tensorDrift_pairing, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hpairingVector, Matrix.mulVec_sub, Matrix.mulVec_smul,
    ← frame_gradient_coefficients data hframe hpoint function] at hcoefficients
  rw [FixedProfileJet.tensorDrift, hcorrection,
    frame_slope_vector data hframe hpoint prescribed function scale hscale]
  change _ - _ • ((data.frameGram frame point)⁻¹ *ᵥ
    (fun i => mvfderiv (I := 𝓡∂ 3) function point (frame i point))) = _
  have hgrad : FixedProfileJet.gradient (data.frameGram frame point)⁻¹
      (frameJet data frame prescribed function point) =
      vectorFrame data frame (data.gradient function) point :=
    (frame_gradient_coefficients data hframe hpoint function).symm
  rw [hgrad, ← frame_gradient_coefficients data hframe hpoint function, ← hpairing]
  rw [← hcolumns]
  exact hcoefficients.symm

theorem frame_vector_load (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (homotopy : ℝ) :
    FixedProfileJet.vectorLoad (data.frameGram frame point)⁻¹
        (tensorFrame frame data.secondFundamentalForm point) scale hscale homotopy
        (frameJet data frame prescribed function point) =
      vectorFrame data frame (vectorLoad data prescribed function scale hscale homotopy) point := by
  obtain ⟨hnorm, hheight, hD, hflux, hweight, hcorrection⟩ :=
    frame_scalar_fields data hframe hpoint prescribed function scale hscale
  rw [FixedProfileJet.vectorLoad, hweight, frame_tensor_drift data hframe hpoint prescribed function scale hscale]
  funext index
  simp only [vectorFrame, vectorLoad, map_smul, Pi.smul_apply]

end Frame

end

end JSPPenrose.IntrinsicFixedProfileSecondMap
