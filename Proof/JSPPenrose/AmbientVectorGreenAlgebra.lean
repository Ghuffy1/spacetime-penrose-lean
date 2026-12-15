module

public import JSPPenrose.MetricDivergenceProduct
public import JSPPenrose.GreenPartitionCancellation
public import JSPPenrose.FiniteGradientRepresentation

/-!
A finite gradient representation turns an arbitrary ambient vector field
Green integrand into a sum of the existing scalar Green integrands.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

def vectorGreenIntegrand (data : SmoothInitialData M) (field : SpatialVectorField M)
    (test : M → ℝ) (point : M) : ℝ :=
  mvfderiv (I := 𝓡∂ 3) test point (field point) + test point * data.vectorDivergence field point

theorem vectorDivergence_gradient (data : SmoothInitialData M) (function : M → ℝ)
    (point : M) : data.vectorDivergence (data.gradient function) point = data.laplacian function point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent point)
  rw [data.laplacian_eq_sum function point basis]
  unfold vectorDivergence
  rw [LinearMap.trace_eq_sum_inner _ basis]
  apply Finset.sum_congr rfl
  intro index _
  change data.metric.inner point (basis index) (data.connection (data.gradient function) point (basis index)) =
    data.metric.inner point (data.connection (data.gradient function) point (basis index)) (basis index)
  exact data.metric.symm point _ _

theorem vectorGreenIntegrand_smul_gradient (data : SmoothInitialData M)
    (coefficient function test : M → ℝ) {point : M}
    (hcoefficient : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function point)
    (htest : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ test point) :
    data.vectorGreenIntegrand (fun other => coefficient other • data.gradient function other) test point =
      data.scalarGreenIntegrand function (fun other => coefficient other * test other) point := by
  have hdivergence := data.vectorDivergence_smul
    (hcoefficient.mdifferentiableAt (by simp))
    ((data.gradient_smooth hfunction).mdifferentiableAt (by simp))
  have hproduct : mvfderiv (I := 𝓡∂ 3) (fun other => coefficient other * test other) point
      (data.gradient function point) =
        coefficient point * mvfderiv (I := 𝓡∂ 3) test point (data.gradient function point) +
          test point * mvfderiv (I := 𝓡∂ 3) coefficient point (data.gradient function point) := by
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      using congrArg (fun covector : SpatialTangent point →L[ℝ] ℝ => covector (data.gradient function point))
        (mvfderiv_fun_mul (hcoefficient.mdifferentiableAt (by simp)) (htest.mdifferentiableAt (by simp)))
  simp only [vectorGreenIntegrand, scalarGreenIntegrand, map_smul, smul_eq_mul]
  change data.vectorDivergence (fun y => coefficient y • data.gradient function y) point = _ at hdivergence
  rw [hdivergence, data.vectorDivergence_gradient, hproduct]
  ring

theorem vectorDivergence_sum (data : SmoothInitialData M) {index : Type*} [Fintype index]
    (fields : index → SpatialVectorField M) {point : M}
    (hsmooth : ∀ i, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (fields i other)) point) :
    data.vectorDivergence (fun other => ∑ i, fields i other) point =
      ∑ i, data.vectorDivergence (fields i) point := by
  classical
  have hsum (indices : Finset index) :
      data.vectorDivergence (fun other => ∑ i ∈ indices, fields i other) point =
        ∑ i ∈ indices, data.vectorDivergence (fields i) point := by
    induction indices using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        unfold vectorDivergence
        change LinearMap.trace ℝ (SpatialTangent point) ((data.connection (0 : SpatialVectorField M) point).toLinearMap) = _
        rw [data.connection.isCovariantDerivativeOnUniv.zero]
        simp
    | @insert i indices hnot induction =>
        simp only [Finset.sum_insert hnot]
        have hsumSmooth : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
            (fun other => TotalSpace.mk' SpatialPoint other (∑ j ∈ indices, fields j other)) point :=
          ContMDiffAt.sum_section (fun j _ => hsmooth j)
        have hadd := data.vectorDivergence_add ((hsmooth i).mdifferentiableAt (by simp))
          (hsumSmooth.mdifferentiableAt (by simp))
        change data.vectorDivergence (fun other => fields i other + ∑ j ∈ indices, fields j other) point =
          data.vectorDivergence (fields i) point +
            data.vectorDivergence (fun other => ∑ j ∈ indices, fields j other) point at hadd
        rw [hadd]
        rw [induction]
  exact hsum Finset.univ

theorem vectorGreenIntegrand_of_gradient_representation (data : SmoothInitialData M)
    {index : Type*} [Fintype index] (field : SpatialVectorField M)
    (potential coefficient : index → M → ℝ) (test : M → ℝ)
    (hpotential : ∀ i, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (potential i))
    (hcoefficient : ∀ i, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (coefficient i))
    (htest : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ test)
    (hfield : ∀ point, field point = ∑ i, coefficient i point • data.gradient (potential i) point)
    (point : M) :
    data.vectorGreenIntegrand field test point =
      ∑ i, data.scalarGreenIntegrand (potential i) (fun other => coefficient i other * test other) point := by
  have hfieldEq : field = fun other => ∑ i, coefficient i other • data.gradient (potential i) other :=
    funext hfield
  rw [hfieldEq]
  change mvfderiv (I := 𝓡∂ 3) test point _ + test point * data.vectorDivergence _ point = _
  have hsum := data.vectorDivergence_sum (fun i => fun y => coefficient i y • data.gradient (potential i) y) (point := point) (fun i =>
    (hcoefficient i point).smul_section (data.gradient_smooth (hpotential i point)))
  rw [hsum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact data.vectorGreenIntegrand_smul_gradient (coefficient i) (potential i) test
    (hcoefficient i point) (hpotential i point) (htest point)

end

end JSPPenrose.SmoothInitialData
