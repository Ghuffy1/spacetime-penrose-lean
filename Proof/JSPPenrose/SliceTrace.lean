import JSPPenrose.SliceInverse
import JSPPenrose.SliceSecond

/-! The derivative of the trace expressed by covariant derivatives of the second fundamental form. -/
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

local notation "V" => World
local notation "∂ᵥ" => spacePart

variable {F : SliceFrame} {x : E}

theorem pair_right (A B C : CovariantTensor) :
    (∑ a, ∑ b, (∑ c, A a c * C b c) * B a b) =
      ∑ a, ∑ b, A a b * (∑ c, C c b * B a c) := by
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem pair_left (A B C : CovariantTensor) :
    (∑ a, ∑ b, (∑ c, C a c * A c b) * B a b) =
      ∑ a, ∑ b, A a b * (∑ c, C c a * B c b) := by
  rw [Finset.sum_comm,Finset.sum_comm (f := fun a b => A a b * (∑ c, C c a * B c b))]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pair_trace (A B C D : CovariantTensor) :
    (∑ a, ∑ b, (-((∑ c, A a c * C b c) + ∑ c, C a c * A c b) * B a b +
      A a b * D a b)) =
    (∑ a, ∑ b, A a b * (D a b - (∑ c, C c a * B c b) - ∑ c, C c b * B a c)) := by
  simp only [neg_mul,add_mul,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  rw [pair_right,pair_left]
  ring

theorem RegularSlice.trace_derivative (h : RegularSlice F x) (i : I) :
    ∂ₑ i (tensorTrace F.metric F.form) x =
    ∑ a, ∑ b, (F.metric x)⁻¹ a b * (∂ₑ i (fun z => F.form z a b) x -
      (∑ c, coordinateChristoffel F.metric x c i a * F.form x c b) -
      ∑ c, coordinateChristoffel F.metric x c i b * F.form x a c) := by
  have hi (a b : I) : DifferentiableAt ℝ (fun z => (F.metric z)⁻¹ a b) x :=
    (tensorEntryMap a b).differentiableAt.comp x
      ((contDiffAt_tensor_inverse h.here.metric_smooth h.here.positive.det_pos.ne').differentiableAt
        (by simp))
  have hp (a b : I) := (hi a b).mul (h.form_diff a b)
  unfold tensorTrace
  rw [partialDerivative_sum _ (f := fun a z => ∑ b, (F.metric z)⁻¹ a b * F.form z a b)
    (fun a _ => DifferentiableAt.fun_sum fun b _ => hp a b)]
  simp_rw [partialDerivative_sum _ (f := fun b z => (F.metric z)⁻¹ _ b * F.form z _ b)
    (fun b _ => hp _ b),partialDerivative_mul (hi _ _) (h.form_diff _ _),h.here.inverse_part]
  exact pair_trace _ (F.form x) (F.gamma i x) (tensorPartialDerivative i F.form x)

end JSPPenrose.RestCorrection
