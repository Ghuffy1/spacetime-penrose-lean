import JSPPenrose.ConstraintOrders

/-! Quadratic comparison of the full coordinate dominant energy margin with the flat one, including the possible vanishing of the momentum. -/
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

def margin (A H : Field) (y : E) : ℝ :=
  energyDensity (toTensor A) (toTensor H) y -
    Real.sqrt (momentumNormSq (toTensor A) (toTensor H) y)

def flatMargin (A H : Field) (y : E) : ℝ :=
  linearScalar A y / 2 - ‖flatVector H y‖

theorem dec_iff_margin (A H : Field) (y : E) :
    dominantEnergyAt (toTensor A) (toTensor H) y ↔ 0 ≤ margin A H y :=
  sub_nonneg.symm

theorem NearFlat.energy (h : NearFlat l b G K x) :
    FirstOrder l b (fun t => energyDensity (toTensor (G t)) (toTensor (K t)) (x t))
      (fun t => linearScalar (G t) (x t) / 2) := by
  apply (h.energy_expansion.div 2).congr _ (fun _ => rfl)
  filter_upwards with t
  ring

theorem NearFlat.momentum_norm (h : NearFlat l b G K x) :
    FirstOrder l b
      (fun t => Real.sqrt (momentumNormSq (toTensor (G t)) (toTensor (K t)) (x t)))
      (fun t => ‖flatVector (K t) (x t)‖) := by
  have he : (fun t => ‖momentumVector (G t) (K t) (x t)‖ - ‖flatVector (K t) (x t)‖)
      =O[l] sqScale b := order_of_pointwise h.momentum_error fun t => abs_norm_sub_norm_le _ _
  exact ⟨h.flat_momentum_order,(h.momentum_norm_error.add he).congr
    (fun _ => by ring) (fun _ => rfl)⟩

theorem NearFlat.margin_expansion (h : NearFlat l b G K x) :
    FirstOrder l b (fun t => margin (G t) (K t) (x t))
      (fun t => flatMargin (G t) (K t) (x t)) :=
  h.energy.sub h.momentum_norm

end JSPPenrose.RestCorrection
