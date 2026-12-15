import JSPPenrose.PhysicalShellDeficit
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! An entrywise comparison on Euclidean space implies positive definiteness and uniform comparison in every direction. -/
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

open Matrix

theorem normForm_matrix (A : CovariantTensor) (v : I → ℝ) :
    star v ⬝ᵥ A *ᵥ v = normForm A (WithLp.toLp 2 v) := by
  simp only [dotProduct,mulVec,Pi.star_apply,star_trivial,normForm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    change v i * (A i j * v j) = A i j * v i * v j
    ring

theorem positive_of_error {A : CovariantTensor} (ha : ∀ i j, A i j = A j i)
    (he : matrixError A < 1) : A.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simpa only [Matrix.conjTranspose_apply,star_trivial] using ha j i
  intro v hv
  rw [normForm_matrix]
  let u : E := WithLp.toLp 2 v
  have hu : u ≠ 0 := by
    intro h
    apply hv
    exact congrArg WithLp.ofLp h
  have hb := form_difference A u
  have ht := mul_lt_mul_of_pos_right he (sq_pos_of_pos (norm_pos_iff.mpr hu))
  change 0 < normForm A u
  linarith only [ht,hb,neg_le_abs (normForm A u - ‖u‖^2)]

theorem error_comparison {A : CovariantTensor} {ε : ℝ} (he : matrixError A ≤ ε) (v : E) :
    (1-ε)*‖v‖^2 ≤ normForm A v ∧ normForm A v ≤ (1+ε)*‖v‖^2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((form_difference A v).trans
    (mul_le_mul_of_nonneg_right he (sq_nonneg _)))
  constructor <;> linarith

end JSPPenrose.RestCorrection
