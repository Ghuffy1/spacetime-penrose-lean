import JSPPenrose.MomentumFirstOrder

/-! Comparison of the inverse metric norm of a covector with the Euclidean norm. The estimate keeps a full factor of the norm, even near zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

def matrixError (A : CovariantTensor) : ℝ :=
  ∑ i, ∑ j, |A i j - (1 : CovariantTensor) i j|

def normForm (A : CovariantTensor) (v : E) : ℝ := ∑ i, ∑ j, A i j * v i * v j

theorem flat_norm_form (v : E) : normForm 1 v = ‖v‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,normForm]
  simp [Matrix.one_apply,pow_two]

theorem component_abs (v : E) (i : I) : |v i| ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f := fun j => (v j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem form_difference (A : CovariantTensor) (v : E) :
    |normForm A v - ‖v‖^2| ≤ matrixError A * ‖v‖^2 := by
  conv_lhs => rw [←flat_norm_form v]
  simp only [normForm,matrixError,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [←sub_mul,←sub_mul,abs_mul,abs_mul,pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (component_abs v i) (component_abs v j) (abs_nonneg _) (norm_nonneg _))
    (abs_nonneg _)

theorem norm_comparison (A : CovariantTensor) (v : E) :
    |Real.sqrt (normForm A v) - ‖v‖| ≤ matrixError A * ‖v‖ := by
  by_cases hv : ‖v‖ = 0
  · have h := norm_eq_zero.mp hv
    simp [h,normForm]
  have hpos := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  have hm : 0 ≤ matrixError A :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd := form_difference A v
  by_cases hq : 0 ≤ normForm A v
  · apply le_of_mul_le_mul_right _ hpos
    calc
      _ ≤ |Real.sqrt (normForm A v) - ‖v‖| * (Real.sqrt (normForm A v) + ‖v‖) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (abs_nonneg _)
      _ = |normForm A v - ‖v‖^2| := by
        rw [← abs_of_nonneg (show 0 ≤ Real.sqrt (normForm A v) + ‖v‖ by positivity),
          ← abs_mul,mul_comm,←sq_sub_sq,Real.sq_sqrt hq]
      _ ≤ _ := hd.trans (le_of_eq (by ring))
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hq),zero_sub,abs_neg,abs_norm]
    apply le_of_mul_le_mul_right _ hpos
    nlinarith [neg_le_abs (normForm A v - ‖v‖^2)]

end JSPPenrose.RestCorrection
