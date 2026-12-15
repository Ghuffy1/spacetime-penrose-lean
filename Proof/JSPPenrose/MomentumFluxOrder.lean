import JSPPenrose.ConstraintIntegrals
import JSPPenrose.EnergyFluxLimit

/-! The quadratic part of the ADM momentum integrand. -/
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

theorem NearFlat.trace_first : FirstOrder l b
    (fun t => tensorTrace (toTensor (G t)) (toTensor (K t)) (x t))
    (fun t => traceFlat (K t) (x t)) := by
  have hr (i j : I) := (FirstOrder.exact (h.form i j)).coeff h.small (h.inverse_difference i j)
  have hv i := FirstOrder.sum (s := Finset.univ) (hr i)
  apply (FirstOrder.sum (s := Finset.univ) hv).congr (EventuallyEq.refl _ _)
  intro t
  exact Finset.sum_congr rfl fun i _ => row_apply i (fun j => K t i j (x t))

theorem NearFlat.flux_component (i j : I) : FirstOrder l b
    (fun t => K t i j (x t) -
      tensorTrace (toTensor (G t)) (toTensor (K t)) (x t) * G t i j (x t))
    (fun t => traceChange 1 (K t) i j (x t)) := by
  apply ((FirstOrder.exact (h.form i j)).sub (h.trace_first.coeff h.small (h.zero i j))).congr
  · filter_upwards with t
    rw [mul_comm]
  · intro t
    by_cases e : i = j <;> simp [traceChange,Matrix.one_apply,e]

theorem NearFlat.radial_error (i : I) :
    (fun t => momentumFluxIntegrand (toTensor (G t)) (toTensor (K t)) i (x t) -
      ∑ j, traceChange 1 (K t) i j (x t) * (x t j / ‖x t‖)) =O[l] sqScale b := by
  have hr (j : I) : (fun t => x t j / ‖x t‖) =O[l] fun _ => (1:ℝ) := by
    apply IsBigO.of_bound 1
    filter_upwards with t
    by_cases hx : x t = 0
    · simp [hx]
    simpa only [norm_one,mul_one] using norm_radialCoordinate_le (norm_pos_iff.mpr hx) j
  have hu j := order_mul_bounded (h.flux_component i j).error (hr j)
  apply (order_sum (s := Finset.univ) hu).congr _ (fun _ => rfl)
  intro t
  simp only [momentumFluxIntegrand,toTensor,Matrix.of_apply,sub_mul,Finset.sum_sub_distrib]

end JSPPenrose.RestCorrection
