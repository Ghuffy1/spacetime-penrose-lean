import JSPPenrose.NearFlatFields

/-! Derivative of an inverse-metric contraction with a first-order quantity. The term differentiating the coefficient is quadratic. -/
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

variable {T : Type*} {l : Filter T} {b : T → ℝ}

variable {G K : T → Field} {x : T → E}

def inverseEntry (A : Field) (i j : I) (y : E) : ℝ := (toTensor A y)⁻¹ i j

theorem inverse_diff {A : Field} (ha : Regular A) {y : E}
    (hd : (toTensor A y).det ≠ 0) (i j : I) :
    DifferentiableAt ℝ (inverseEntry A i j) y :=
  differentiableAt_pi.mp (differentiableAt_pi.mp
    ((contDiffAt_tensor_inverse ha.tensor.contDiffAt hd).differentiableAt (by simp)) i) j

variable (h : NearFlat l b G K x)
include h

theorem NearFlat.inverse_deriv (a i j : I) :
    (fun t => ∂ₑ a (inverseEntry (G t) i j) (x t)) =O[l] b := by
  have he : (fun t => ∑ k, (∑ p, inverseEntry (G t) i p (x t) *
      ∂ₑ a (G t p k) (x t)) * inverseEntry (G t) k j (x t)) =O[l] b :=
    order_sum fun k => order_mul_bounded
      (order_sum fun p => order_bounded_mul (h.inverse_order i p) (h.first a p k))
      (h.inverse_order k j)
  apply he.neg_left.congr' _ (EventuallyEq.refl _ _)
  filter_upwards [h.det_eventually] with t ht
  have e := congrArg (fun A : CovariantTensor => A i j)
    (tensorPartialDerivative_inverse (h.metric t).tensor.contDiffAt ht a)
  simpa only [inverseEntry,tensorPartialDerivative,Matrix.neg_apply,Matrix.mul_apply,
    toTensor,Matrix.of_apply] using! e.symm

theorem NearFlat.raised_deriv {u : T → E → ℝ} (hs : ∀ t, ContDiff ℝ ∞ (u t))
    (hu : (fun t => u t (x t)) =O[l] b) (a i j : I)
    (hd : (fun t => ∂ₑ a (u t) (x t)) =O[l] b) :
    FirstOrder l b (fun t => ∂ₑ a (fun z => inverseEntry (G t) i j z * u t z) (x t))
      (fun t => (1 : CovariantTensor) i j * ∂ₑ a (u t) (x t)) := by
  have h₁ := FirstOrder.remainder ((h.inverse_deriv a i j).mul hu)
  have h₂ := (FirstOrder.exact hd).coeff h.small (h.inverse_difference i j)
  apply (h₁.add h₂).congr _ (fun t => zero_add _)
  filter_upwards [h.det_eventually] with t ht
  exact (partialDerivative_mul (inverse_diff (h.metric t) ht i j)
    ((hs t).differentiable (by simp) (x t)) a).symm

end JSPPenrose.RestCorrection
