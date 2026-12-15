module

public import JSPPenrose.FiniteScalarCalculus

/-! The intrinsic Hessian of a C2 scalar is continuous in smooth local frames. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem hessianTensor_pairing_continuousAt_two (data : SmoothInitialData M)
    {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    {first second : SpatialVectorField M}
    (hfirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (first other)) point)
    (hsecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (second other)) point) :
    ContinuousAt (fun other => data.hessianTensor function other (first other) (second other)) point := by
  letI : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 M)
  have hderivative := hfunction.mvfderiv
    (hsecond.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hfirstTerm := hderivative.mvfderiv
    (hfirst.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)) (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)
  have hconnection := data.connection_apply_smooth hfirst hsecond
  have hsecondTerm := (hfunction.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).mvfderiv
    (hconnection.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)) (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)
  apply (hfirstTerm.sub hsecondTerm).continuousAt.congr_of_eventuallyEq
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hfunction,
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp
      (hsecond.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))] with other hf hs
  exact (data.hessianTensor_apply_of_contMDiffAt_two hf
    (hs.mdifferentiableAt (by norm_num)) (first other))

theorem hessianTensor_pairing_continuousAt_two_of_one_fields (data : SmoothInitialData M)
    {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    {first second : SpatialVectorField M}
    (hfirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun other => TotalSpace.mk' SpatialPoint other (first other)) point)
    (hsecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun other => TotalSpace.mk' SpatialPoint other (second other)) point) :
    ContinuousAt (fun other => data.hessianTensor function other (first other) (second other)) point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) point
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  let frame := trivialization.localFrame basis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt _ _ point
  let firstCoefficient := fun index other => ∑ j,
    (data.frameGram frame other)⁻¹ index j * data.metric.inner other (first other) (frame j other)
  let secondCoefficient := fun index other => ∑ j,
    (data.frameGram frame other)⁻¹ index j * data.metric.inner other (second other) (frame j other)
  have hfirstCoefficient (index : SpatialIndex) : ContinuousAt (firstCoefficient index) point := by
    apply tendsto_finsetSum Finset.univ
    intro j _
    exact (data.frameInverseGram_smoothAt hframe trivialization.open_baseSet hpoint index j).continuousAt.mul
      (hfirst.inner_bundle ((hframe.contMDiffAt trivialization.open_baseSet hpoint j).of_le (by simp))).continuousAt
  have hsecondCoefficient (index : SpatialIndex) : ContinuousAt (secondCoefficient index) point := by
    apply tendsto_finsetSum Finset.univ
    intro j _
    exact (data.frameInverseGram_smoothAt hframe trivialization.open_baseSet hpoint index j).continuousAt.mul
      (hsecond.inner_bundle ((hframe.contMDiffAt trivialization.open_baseSet hpoint j).of_le (by simp))).continuousAt
  have hsum : ContinuousAt (fun other => ∑ i, ∑ j,
      firstCoefficient i other * secondCoefficient j other *
        data.hessianTensor function other (frame i other) (frame j other)) point := by
    apply tendsto_finsetSum Finset.univ
    intro i _
    apply tendsto_finsetSum Finset.univ
    intro j _
    exact ((hfirstCoefficient i).mul (hsecondCoefficient j)).mul
      (data.hessianTensor_pairing_continuousAt_two hfunction
        (hframe.contMDiffAt trivialization.open_baseSet hpoint i)
        (hframe.contMDiffAt trivialization.open_baseSet hpoint j))
  apply hsum.congr_of_eventuallyEq
  filter_upwards [trivialization.open_baseSet.mem_nhds hpoint] with other hother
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
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem laplacian_continuousAt_two (data : SmoothInitialData M)
    {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    ContinuousAt (data.laplacian function) point := by
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) point
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  let frame := trivialization.localFrame basis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt _ _ point
  have hsum : ContinuousAt (fun other => ∑ i, ∑ j,
      (data.frameGram frame other)⁻¹ i j *
        data.hessianTensor function other (frame i other) (frame j other)) point := by
    apply tendsto_finsetSum Finset.univ
    intro i _
    apply tendsto_finsetSum Finset.univ
    intro j _
    exact (data.frameInverseGram_smoothAt hframe trivialization.open_baseSet hpoint i j).continuousAt.mul
      (data.hessianTensor_pairing_continuousAt_two hfunction
        (hframe.contMDiffAt trivialization.open_baseSet hpoint i)
        (hframe.contMDiffAt trivialization.open_baseSet hpoint j))
  apply hsum.congr_of_eventuallyEq
  filter_upwards [trivialization.open_baseSet.mem_nhds hpoint] with other hother
  exact data.intrinsicTrace_eq_frameSum (data.hessianTensor function) hframe hother

end

end JSPPenrose.SmoothInitialData
