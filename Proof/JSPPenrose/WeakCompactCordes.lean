module

public import JSPPenrose.WeakCompactHessian

/-! Cordes absorption for genuine compactly supported weak second derivatives. -/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Topology
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Embedding

def weakPrincipalValue (coefficient : TensorField)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  -matrixContraction (coefficient point) (fun row column => second row column point)

private theorem weak_trace_eq_defect_add_principal
    (coefficient : TensorField) (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (point : SpatialPoint) :
    weakHessianTrace second point =
      -matrixContraction (coefficient point - 1) (fun row column => second row column point) -
        weakPrincipalValue coefficient second point := by
  have hidentity : (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (1 : CovariantTensor) row column * second row column point) =
      weakHessianTrace second point := by
    simp [weakHessianTrace, Matrix.one_apply]
  simp only [matrixContraction, weakPrincipalValue, Matrix.sub_apply, sub_mul,
    Finset.sum_sub_distrib]
  rw [hidentity]
  ring

theorem weak_compact_hessian_energy_le_of_frobenius_defect
    (function : SpatialPoint → ℝ) (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hfunction : MemLp function 2 volume) (hsupport : HasCompactSupport function)
    (hfirstMem : ∀ row, MemLp (first row) 2 volume)
    (hsecondMem : ∀ row column, MemLp (second row column) 2 volume)
    (hfirst : HasWeakFDerivOn (⊤ : Opens SpatialPoint) function (gradCLM first) volume)
    (hsecond : ∀ row, HasWeakFDerivOn (⊤ : Opens SpatialPoint)
      (first row) (gradCLM (second row)) volume)
    (coefficient : TensorField)
    (hcoefficient : ∀ row column, AEStronglyMeasurable
      (fun point => coefficient point row column) volume)
    (defect : ℝ) (hdefect : 0 ≤ defect) (hdefectSmall : defect < 1)
    (hclose : ∀ᵐ point ∂volume,
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        (coefficient point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2) :
    (1 - defect) ^ 2 * (∫ point, weakHessianSquare second point) ≤
      ∫ point, weakPrincipalValue coefficient second point ^ 2 := by
  classical
  let error := fun point => matrixContraction (coefficient point - 1)
    (fun row column => second row column point)
  have hhessian : Integrable (weakHessianSquare second) volume := by
    change Integrable (fun point => ∑ row : SpatialIndex, ∑ column : SpatialIndex,
      second row column point ^ 2) volume
    exact integrable_finsetSum _ fun row _ =>
      integrable_finsetSum _ fun column _ => (hsecondMem row column).integrable_sq
  have htraceMem : MemLp (weakHessianTrace second) 2 volume := by
    change MemLp (∑ row : SpatialIndex, second row row) 2 volume
    exact memLp_finsetSum' Finset.univ fun row _ => hsecondMem row row
  have htrace := htraceMem.integrable_sq
  have henergy := weak_hessian_energy_le_trace_energy function first second hfunction hsupport
    hfirstMem hsecondMem hfirst hsecond
  have herror : ∀ᵐ point ∂volume, error point ^ 2 ≤ defect ^ 2 * weakHessianSquare second point := by
    filter_upwards [hclose] with point hpoint
    exact (matrix_contraction_sq_le_frobenius _ _).trans
      (mul_le_mul_of_nonneg_right (by simpa only [Matrix.sub_apply] using hpoint)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hprincipalMeasurable : AEStronglyMeasurable
      (fun point => weakPrincipalValue coefficient second point ^ 2) volume := by
    have hprincipal : AEStronglyMeasurable (weakPrincipalValue coefficient second) volume := by
      unfold weakPrincipalValue matrixContraction
      exact (Finset.univ.aestronglyMeasurable_fun_sum fun row _ =>
        Finset.univ.aestronglyMeasurable_fun_sum fun column _ =>
          (hcoefficient row column).mul (hsecondMem row column).aestronglyMeasurable).neg
    exact hprincipal.pow 2
  have hprincipalBound : ∀ᵐ point ∂volume,
      weakPrincipalValue coefficient second point ^ 2 ≤
        2 * weakHessianTrace second point ^ 2 + 2 * defect ^ 2 * weakHessianSquare second point := by
    filter_upwards [herror] with point herrorAt
    have hidentity := weak_trace_eq_defect_add_principal coefficient second point
    change weakHessianTrace second point = -error point - weakPrincipalValue coefficient second point
      at hidentity
    have hvalue : weakPrincipalValue coefficient second point =
        -weakHessianTrace second point - error point := by linarith only [hidentity]
    rw [hvalue]
    nlinarith only [herrorAt,
      sq_nonneg (weakHessianTrace second point - error point)]
  have hprincipal : Integrable (fun point => weakPrincipalValue coefficient second point ^ 2) volume := by
    apply ((htrace.const_mul 2).add (hhessian.const_mul (2 * defect ^ 2))).mono' hprincipalMeasurable
    filter_upwards [hprincipalBound] with point hpoint
    simpa only [Real.norm_eq_abs, abs_pow, sq_abs, Pi.add_apply] using hpoint
  by_cases hzero : defect = 0
  · have hprincipalEqual : (fun point => weakPrincipalValue coefficient second point ^ 2)
        =ᵐ[volume] fun point => weakHessianTrace second point ^ 2 := by
      filter_upwards [herror] with point herrorAt
      have herrorZero : error point = 0 := by
        rw [hzero, zero_pow two_ne_zero, zero_mul] at herrorAt
        exact sq_eq_zero_iff.mp (le_antisymm herrorAt (sq_nonneg _))
      have hidentity := weak_trace_eq_defect_add_principal coefficient second point
      change weakHessianTrace second point = -error point - weakPrincipalValue coefficient second point
        at hidentity
      rw [herrorZero, neg_zero, zero_sub] at hidentity
      rw [hidentity, neg_sq]
    rw [hzero, sub_zero, one_pow, one_mul, integral_congr_ae hprincipalEqual]
    exact henergy
  have hpositive : 0 < defect := lt_of_le_of_ne hdefect (Ne.symm hzero)
  have hgap : 0 ≤ 1 - defect := sub_nonneg.mpr hdefectSmall.le
  have hweighted : ∀ᵐ point ∂volume,
      defect * (1 - defect) * weakHessianTrace second point ^ 2 ≤
        (1 - defect) * defect ^ 2 * weakHessianSquare second point +
          defect * weakPrincipalValue coefficient second point ^ 2 := by
    filter_upwards [herror] with point herrorAt
    have hidentity := weak_trace_eq_defect_add_principal coefficient second point
    change weakHessianTrace second point = -error point - weakPrincipalValue coefficient second point
      at hidentity
    have hscaled := mul_le_mul_of_nonneg_left herrorAt hgap
    have hyoung := sq_nonneg
      ((1 - defect) * error point - defect * weakPrincipalValue coefficient second point)
    rw [hidentity]
    nlinarith only [hscaled, hyoung]
  have hintegral := integral_mono_ae (htrace.const_mul (defect * (1 - defect)))
    ((hhessian.const_mul ((1 - defect) * defect ^ 2)).add (hprincipal.const_mul defect)) hweighted
  simp only [Pi.add_apply] at hintegral
  rw [integral_add (hhessian.const_mul ((1 - defect) * defect ^ 2)) (hprincipal.const_mul defect),
    integral_const_mul, integral_const_mul, integral_const_mul] at hintegral
  have henergyWeighted := mul_le_mul_of_nonneg_left henergy (mul_nonneg hdefect hgap)
  apply (mul_le_mul_iff_right₀ hpositive).mp
  nlinarith only [hintegral, henergyWeighted]

end

end JSPPenrose.CompactFlatHessian
