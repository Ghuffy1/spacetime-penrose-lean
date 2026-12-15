module

public import JSPPenrose.Hessian

/-!
Twice continuously differentiable scalar functions have a continuously
differentiable metric gradient. These hypotheses give the intrinsic
Hessian field formula at this finite regularity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Matrix Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem section_contMDiffAt_one_of_metric_pairings (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {domain : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame domain)
    (hdomain : IsOpen domain) {point : M} (hpoint : point ∈ domain)
    (sectionField : SpatialVectorField M)
    (hpairing : ∀ index, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1
      (fun other => data.metric.inner other (sectionField other) (frame index other)) point) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun other => TotalSpace.mk' SpatialPoint other (sectionField other)) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgram : ∀ i j, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun other => data.frameGram frame other i j) point := by
    intro i j
    exact (hframe.contMDiffAt hdomain hpoint i).inner_bundle
      (hframe.contMDiffAt hdomain hpoint j)
  let weight (index : SpatialIndex) (other : M) := ∑ j,
    (data.frameGram frame other)⁻¹ index j *
      data.metric.inner other (sectionField other) (frame j other)
  have hweight (index : SpatialIndex) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (weight index) point := by
    apply ContMDiffAt.sum
    intro j _
    exact ((contMDiffAt_matrix_inverse_entry hgram
      (data.frameGram_det_ne_zero hframe hpoint) index j).of_le (by simp)).mul (hpairing j)
  have hcombination : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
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

theorem gradient_contMDiffAt_one (data : SmoothInitialData M)
    {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun other => TotalSpace.mk' SpatialPoint other (data.gradient function other)) point := by
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 M)
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) point
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt SpatialPoint _ point
  apply data.section_contMDiffAt_one_of_metric_pairings hframe
    trivialization.open_baseSet hpoint
  intro index
  have hderivative := hfunction.mvfderiv
    ((hframe.contMDiffAt trivialization.open_baseSet hpoint index).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  simpa only [data.gradient_pairing] using hderivative

theorem hessianTensor_apply_of_contMDiffAt_two (data : SmoothInitialData M)
    {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    {field : SpatialVectorField M}
    (hfield : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) point)
    (direction : SpatialTangent point) :
    data.hessianTensor function point direction (field point) =
      mvfderiv (I := 𝓡∂ 3) (fun other => mvfderiv (I := 𝓡∂ 3) function other (field other))
          point direction -
        mvfderiv (I := 𝓡∂ 3) function point (data.connection field point direction) := by
  have hgradient := (data.gradient_contMDiffAt_one hfunction).mdifferentiableAt (by norm_num)
  have hcompatibility := data.connection_metricDerivative_zero direction hgradient hfield
  simp only [tensorDerivativeOnFields, data.gradient_pairing] at hcompatibility
  rw [data.hessianTensor_apply]
  linarith

end

end JSPPenrose.SmoothInitialData
