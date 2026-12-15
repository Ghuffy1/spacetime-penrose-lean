import JSPPenrose.JointFieldJet

/-! The finite jet and frame coefficients are those of the original intrinsic fields. -/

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

include hframe hpoint

theorem frame_trace (tensor : IntrinsicTensorField M) :
    FixedProfileJet.tensorTrace (data.frameGram frame point)⁻¹ (tensorFrame frame tensor point) =
      data.intrinsicTrace tensor point :=
  (data.intrinsicTrace_eq_frameSum tensor hframe hpoint).symm

theorem frame_tensor_norm (tensor : IntrinsicTensorField M) :
    FixedProfileJet.tensorNormSq (data.frameGram frame point)⁻¹ (tensorFrame frame tensor point) =
      data.intrinsicTensorNormSq tensor point :=
  (data.intrinsicTensorNormSq_eq_frameSum tensor hframe hpoint).symm

theorem frame_height_covector (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (hprescribed : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    FixedProfileJet.heightCovector (data.frameGram frame point)⁻¹ scale hscale
        (frameJet data frame prescribed function point) =
      fun index => mvfderiv (I := 𝓡∂ 3) (height data prescribed function scale hscale)
        point (frame index point) := by
  obtain ⟨hnorm, hheight, hD, hflux, hweight, hcorrection⟩ :=
    frame_scalar_fields data hframe hpoint prescribed function scale hscale
  have hgradient := frame_gradient_coefficients data hframe hpoint function
  funext index
  have hhessian :
      ∑ column, data.hessianTensor function point (frame index point) (frame column point) *
        ((data.frameGram frame point)⁻¹ *ᵥ
          (fun i => mvfderiv (I := 𝓡∂ 3) function point (frame i point))) column =
      data.hessianTensor function point (frame index point) (data.gradient function point) := by
    have h := congrArg (data.hessianTensor function point (frame index point))
      (frame_vector_expansion data hframe hpoint (data.gradient function))
    simp only [map_sum, map_smul, smul_eq_mul] at h
    rw [← hgradient]
    calc
      _ = ∑ column, vectorFrame data frame (data.gradient function) point column *
          data.hessianTensor function point (frame index point) (frame column point) :=
        Finset.sum_congr rfl fun column _ => mul_comm _ _
      _ = _ := h.symm
  rw [height_differential_of_two data prescribed function scale hscale hprescribed hfunction]
  simp only [FixedProfileJet.heightCovector, FixedProfileJet.response, hheight, hnorm,
    hflux]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, FixedProfileJet.gradient,
    Matrix.mulVec, dotProduct, frameJet] at hhessian ⊢
  rw [hhessian]

theorem frame_sum_tensor (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale) :
    FixedProfileJet.sumTensor (data.frameGram frame point)⁻¹
        (tensorFrame frame data.secondFundamentalForm point) scale hscale
        (frameJet data frame prescribed function point) =
      tensorFrame frame (sumTensor data prescribed function scale hscale) point := by
  obtain ⟨hnorm, hheight, hD, hflux, hweight, hcorrection⟩ :=
    frame_scalar_fields data hframe hpoint prescribed function scale hscale
  funext first second
  simp only [FixedProfileJet.sumTensor, hflux]
  simp only [Matrix.add_apply, Matrix.smul_apply,
    frameJet, tensorFrame, sumTensor, add_apply,
    smul_apply, smul_eq_mul]

theorem frame_trace_value (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale) :
    FixedProfileJet.traceValue (data.frameGram frame point)⁻¹
        (tensorFrame frame data.secondFundamentalForm point) scale hscale
        (frameJet data frame prescribed function point) =
      traceValue data prescribed function scale hscale point := by
  obtain ⟨hnorm, hheight, hD, hflux, hweight, hcorrection⟩ :=
    frame_scalar_fields data hframe hpoint prescribed function scale hscale
  rw [FixedProfileJet.traceValue, frame_sum_tensor data hframe hpoint prescribed function scale hscale,
    frame_trace data hframe hpoint, hcorrection, traceValue_eq_sumTensor]
  have hpairing : FixedProfileJet.tensorPairing
      (tensorFrame frame (sumTensor data prescribed function scale hscale) point)
      (FixedProfileJet.gradient (data.frameGram frame point)⁻¹
        (frameJet data frame prescribed function point))
      (FixedProfileJet.gradient (data.frameGram frame point)⁻¹
        (frameJet data frame prescribed function point)) =
      sumTensor data prescribed function scale hscale point
        (data.gradient function point) (data.gradient function point) := by
    simpa only [FixedProfileJet.gradient, frameJet,
      frame_gradient_coefficients data hframe hpoint function] using
        (frame_tensor_pairing data hframe hpoint (sumTensor data prescribed function scale hscale)
          (data.gradient function) (data.gradient function)).symm
  rw [hpairing]

theorem frame_difference_tensor (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (hprescribed : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    FixedProfileJet.differenceTensor (data.frameGram frame point)⁻¹
        (tensorFrame frame data.secondFundamentalForm point) scale hscale
        (frameJet data frame prescribed function point) =
      tensorFrame frame (differenceTensor data prescribed function scale hscale) point := by
  obtain ⟨hnorm, hheight, hD, hflux, hweight, hcorrection⟩ :=
    frame_scalar_fields data hframe hpoint prescribed function scale hscale
  rw [FixedProfileJet.differenceTensor, frame_sum_tensor data hframe hpoint prescribed function scale hscale,
    frame_height_covector data hframe hpoint prescribed function scale hscale hprescribed hfunction]
  funext first second
  simp only [hheight, hflux]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, tensorFrame, differenceTensor, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply, slopeVector, map_smul, frameJet, smul_eq_mul, data.gradient_pairing]
  ring

end Frame

end

end JSPPenrose.IntrinsicFixedProfileSecondMap
