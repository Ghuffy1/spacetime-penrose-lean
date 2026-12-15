import JSPPenrose.FlatLinearIdentities
import JSPPenrose.TraceFirstOrder

/-! The momentum constraint differs from the divergence of the flat trace reversal by a quadratic error. -/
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

theorem NearFlat.div_entry (i a c : I) :
    FirstOrder l b (fun t =>
      ∂ₑ a (K t c i) (x t) -
        (∑ j, coordinateChristoffel (toTensor (G t)) (x t) j a c * K t j i (x t)) -
        (∑ j, coordinateChristoffel (toTensor (G t)) (x t) j a i * K t c j (x t)))
      (fun t => ∂ₑ a (K t c i) (x t)) := by
  have h₁ := FirstOrder.remainder
    (order_sum (s := Finset.univ) fun j => (h.gamma_order j a c).mul (h.form j i))
  have h₂ := FirstOrder.remainder
    (order_sum (s := Finset.univ) fun j => (h.gamma_order j a i).mul (h.form c j))
  exact (((FirstOrder.exact (h.formDeriv a c i)).sub h₁).sub h₂).congr
    (EventuallyEq.refl _ _) (fun _ => by simp)

theorem NearFlat.divergence_expansion (i : I) :
    FirstOrder l b (fun t => tensorDivergence (toTensor (G t)) (toTensor (K t)) (x t) i)
      (fun t => ∑ a, ∂ₑ a (K t i a) (x t)) := by
  have h₁ (a c : I) := (h.div_entry i a c).coeff h.small (h.inverse_difference a c)
  have h₂ (a : I) := FirstOrder.sum (s := Finset.univ) (h₁ a)
  apply (FirstOrder.sum (s := Finset.univ) h₂).congr (EventuallyEq.refl _ _)
  intro t
  apply Finset.sum_congr rfl
  intro a _
  rw [h.symK t i a]
  exact row_apply a (fun c => ∂ₑ a (K t c i) (x t))

theorem NearFlat.momentum_expansion (i : I) :
    FirstOrder l b (fun t => momentumDensity (toTensor (G t)) (toTensor (K t)) (x t) i)
      (fun t => linearMomentum (K t) i (x t)) :=
  ((h.divergence_expansion i).sub (h.trace_deriv i)).congr (EventuallyEq.refl _ _)
    (fun t => (flat_linear_vector (h.tensor t) i _).symm)

end JSPPenrose.RestCorrection
