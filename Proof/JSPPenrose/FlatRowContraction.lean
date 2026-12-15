import JSPPenrose.RaiseDerivative

/-! Raising a spatial index preserves first-order size. The derivative agrees to first order with the flat derivative. -/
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

def raiseRow (A : Field) (i : I) (u : I → E → ℝ) (y : E) : ℝ :=
  ∑ j, inverseEntry A i j y * u j y

theorem row_apply (i : I) (f : I → ℝ) :
    (∑ j, (1 : CovariantTensor) i j * f j) = f i := by
  simp [Matrix.one_apply]

theorem row_differentiable {A : Field} {y : E} (ha : Regular A)
    (hd : (toTensor A y).det ≠ 0) (i : I) {u : I → E → ℝ} (hs : ∀ j, ContDiff ℝ ∞ (u j)) :
    DifferentiableAt ℝ (raiseRow A i u) y :=
  DifferentiableAt.fun_sum fun j _ =>
    (inverse_diff ha hd i j).mul ((hs j).differentiable (by simp) y)

variable (h : NearFlat l b G K x)
include h

theorem NearFlat.row_order {u : T → I → E → ℝ}
    (hu : ∀ j, (fun t => u t j (x t)) =O[l] b) (i : I) :
    (fun t => raiseRow (G t) i (u t) (x t)) =O[l] b :=
  order_sum (s := Finset.univ) fun j => order_bounded_mul (h.inverse_order i j) (hu j)

theorem NearFlat.row_deriv {u : T → I → E → ℝ} (hs : ∀ t j, ContDiff ℝ ∞ (u t j))
    (hu : ∀ j, (fun t => u t j (x t)) =O[l] b) (a i : I)
    (hd : ∀ j, (fun t => ∂ₑ a (u t j) (x t)) =O[l] b) :
    FirstOrder l b (fun t => ∂ₑ a (raiseRow (G t) i (u t)) (x t))
      (fun t => ∂ₑ a (u t i) (x t)) := by
  have h₁ (j : I) := h.raised_deriv (u := fun t => u t j) (fun t => hs t j) (hu j) a i j (hd j)
  apply (FirstOrder.sum (s := Finset.univ) h₁).congr _ (fun t => row_apply i _)
  filter_upwards [h.det_eventually] with t ht
  exact (partialDerivative_sum _
    (f := fun j z => inverseEntry (G t) i j z * u t j z)
    (fun j _ => (inverse_diff (h.metric t) ht i j).mul
      ((hs t j).differentiable (by simp) (x t))) a).symm

end JSPPenrose.RestCorrection
