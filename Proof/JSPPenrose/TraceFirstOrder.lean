import JSPPenrose.FlatRowContraction

/-! Linearization of the trace, including the derivative falling on the inverse metric. -/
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

variable (h : NearFlat l b G K x)
include h

theorem NearFlat.trace_order :
    (fun t => tensorTrace (toTensor (G t)) (toTensor (K t)) (x t)) =O[l] b :=
  order_sum (s := Finset.univ) fun i => h.row_order (u := fun t => K t i) (h.form i) i

theorem NearFlat.trace_deriv (a : I) :
    FirstOrder l b (fun t => ∂ₑ a (tensorTrace (toTensor (G t)) (toTensor (K t))) (x t))
      (fun t => ∂ₑ a (traceFlat (K t)) (x t)) := by
  have hr (i : I) := h.row_deriv (u := fun t => K t i)
    (fun t => h.tensor t i) (h.form i) a i (h.formDeriv a i)
  apply (FirstOrder.sum (s := Finset.univ) hr).congr
  · filter_upwards [h.det_eventually] with t ht
    exact (partialDerivative_sum Finset.univ
      (f := fun i => raiseRow (G t) i (K t i))
      (fun i _ => row_differentiable (h.metric t) ht i (h.tensor t i)) a).symm
  · intro t
    exact (part_sum (s := Finset.univ) (F := fun i => K t i i) (fun i => h.tensor t i i)
      a (x t)).symm

theorem NearFlat.form_square :
    (fun t => tensorNormSq (toTensor (G t)) (toTensor (K t)) (x t)) =O[l] sqScale b := by
  unfold tensorNormSq
  refine order_sum fun i => order_sum fun j => order_sum fun k => order_sum fun m => ?_
  exact (order_bounded_mul (order_bounded_mul (h.inverse_order i k) (h.inverse_order j m))
    (h.form i j)).mul (h.form k m)

end JSPPenrose.RestCorrection
