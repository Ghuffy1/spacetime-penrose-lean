module

public import JSPPenrose.FiniteHessianContinuity

/-! Continuous tensor evaluations and metric gradients at finite regularity. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem section_contMDiffAt_zero_of_metric_pairings (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {domain : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame domain)
    (hdomain : IsOpen domain) {point : M} (hpoint : point ∈ domain)
    (sectionField : SpatialVectorField M)
    (hpairing : ∀ index, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 0
      (fun other => data.metric.inner other (sectionField other) (frame index other)) point) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (sectionField other)) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  let weight (index : SpatialIndex) (other : M) := ∑ j,
    (data.frameGram frame other)⁻¹ index j *
      data.metric.inner other (sectionField other) (frame j other)
  have hweight (index : SpatialIndex) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 0 (weight index) point := by
    apply ContMDiffAt.sum
    intro j _
    exact ((data.frameInverseGram_smoothAt hframe hdomain hpoint index j).of_le (by simp)).mul
      (hpairing j)
  have hcombination : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (∑ i, weight i other • frame i other)) point :=
    ContMDiffAt.sum_section fun i _ => (hweight i).smul_section
      ((hframe.contMDiffAt hdomain hpoint i).of_le (by simp))
  apply hcombination.congr_of_eventuallyEq
  filter_upwards [hdomain.mem_nhds hpoint] with other hother
  apply congrArg (TotalSpace.mk' SpatialPoint other)
  rw [hframe.coeff_sum_eq sectionField hother]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simpa only [weight, Matrix.mulVec, dotProduct] using
    congrFun (data.frameCoefficients_eq_inverse_gram hframe hother sectionField) i

theorem gradient_contMDiffAt_zero (data : SmoothInitialData M)
    {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function point) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (data.gradient function other)) point := by
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) point
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt SpatialPoint _ point
  apply data.section_contMDiffAt_zero_of_metric_pairings hframe trivialization.open_baseSet hpoint
  intro index
  have hderivative := hfunction.mvfderiv
    ((hframe.contMDiffAt trivialization.open_baseSet hpoint index).of_le (by simp : (0 : ℕ∞ω) ≤ ∞))
    (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)
  simpa only [data.gradient_pairing] using hderivative

theorem tensorEvaluation_contMDiffAt_zero
    {tensor : IntrinsicTensorField M} {point : M}
    (htensor : ContMDiffAt (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) 0
      (fun other => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        other (tensor other)) point)
    {first second : SpatialVectorField M}
    (hfirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (first other)) point)
    (hsecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (second other)) point) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 0 (fun other => tensor other (first other) (second other)) point := by
  have h := ContMDiffAt.clm_bundle_apply₂ (F₁ := SpatialPoint) (F₂ := SpatialPoint) htensor hfirst hsecond
  exact (contMDiffAt_totalSpace_iff.mp h).2

set_option maxHeartbeats 1000000 in
theorem tensor_pairing_continuousAt_of_frame (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M)
    {frame : SpatialIndex → SpatialVectorField M} {domain : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame domain)
    (hdomain : IsOpen domain) {point : M} (hpoint : point ∈ domain)
    (hentry : ∀ i j, ContinuousAt (fun other => tensor other (frame i other) (frame j other)) point)
    {first second : SpatialVectorField M}
    (hfirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (first other)) point)
    (hsecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (second other)) point) :
    ContinuousAt (fun other => tensor other (first other) (second other)) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  let firstCoefficient := fun index other => ∑ j,
    (data.frameGram frame other)⁻¹ index j * data.metric.inner other (first other) (frame j other)
  let secondCoefficient := fun index other => ∑ j,
    (data.frameGram frame other)⁻¹ index j * data.metric.inner other (second other) (frame j other)
  have hfirstCoefficient (index : SpatialIndex) : ContinuousAt (firstCoefficient index) point := by
    apply tendsto_finsetSum Finset.univ
    intro j _
    exact (data.frameInverseGram_smoothAt hframe hdomain hpoint index j).continuousAt.mul
      (hfirst.inner_bundle ((hframe.contMDiffAt hdomain hpoint j).of_le (by simp))).continuousAt
  have hsecondCoefficient (index : SpatialIndex) : ContinuousAt (secondCoefficient index) point := by
    apply tendsto_finsetSum Finset.univ
    intro j _
    exact (data.frameInverseGram_smoothAt hframe hdomain hpoint index j).continuousAt.mul
      (hsecond.inner_bundle ((hframe.contMDiffAt hdomain hpoint j).of_le (by simp))).continuousAt
  have hsum : ContinuousAt (fun other => ∑ i, ∑ j,
      firstCoefficient i other * secondCoefficient j other * tensor other (frame i other) (frame j other)) point := by
    apply tendsto_finsetSum Finset.univ
    intro i _
    apply tendsto_finsetSum Finset.univ
    intro j _
    exact ((hfirstCoefficient i).mul (hsecondCoefficient j)).mul (hentry i j)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hdomain.mem_nhds hpoint] with other hother
  have hfirstExpansion : first other = ∑ i, firstCoefficient i other • frame i other := by
    calc
      first other = ∑ i, hframe.coeff i other (first other) • frame i other :=
        hframe.coeff_sum_eq first hother
      _ = _ := ?_
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    simpa only [firstCoefficient, Matrix.mulVec, dotProduct] using
      congrFun (data.frameCoefficients_eq_inverse_gram hframe hother first) i
  have hsecondExpansion : second other = ∑ i, secondCoefficient i other • frame i other := by
    calc
      second other = ∑ i, hframe.coeff i other (second other) • frame i other :=
        hframe.coeff_sum_eq second hother
      _ = _ := ?_
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    simpa only [secondCoefficient, Matrix.mulVec, dotProduct] using
      congrFun (data.frameCoefficients_eq_inverse_gram hframe hother second) i
  rw [hfirstExpansion, hsecondExpansion]
  simp only [map_sum, map_smul, sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

theorem hessianTensor_pairing_continuousAt_two_of_zero_fields (data : SmoothInitialData M)
    {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    {first second : SpatialVectorField M}
    (hfirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (first other)) point)
    (hsecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (second other)) point) :
    ContinuousAt (fun other => data.hessianTensor function other (first other) (second other)) point := by
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) point
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt SpatialPoint _ point
  exact data.tensor_pairing_continuousAt_of_frame (data.hessianTensor function) hframe
    trivialization.open_baseSet hpoint
    (fun i j => data.hessianTensor_pairing_continuousAt_two hfunction
      (hframe.contMDiffAt trivialization.open_baseSet hpoint i)
      (hframe.contMDiffAt trivialization.open_baseSet hpoint j)) hfirst hsecond

end

end JSPPenrose.SmoothInitialData
