import JSPPenrose.FlatLinearIdentities
import JSPPenrose.TraceFirstOrder

/-! The scalar constraint differs from its Euclidean linearization by a quadratic error. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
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

theorem NearFlat.contracted_gamma (i j : I) :
    FirstOrder l b (fun t => ∑ a,
      (∂ₑ a (fun z => coordinateChristoffel (toTensor (G t)) z a i j) (x t) -
       ∂ₑ j (fun z => coordinateChristoffel (toTensor (G t)) z a i a) (x t)))
      (fun t => linearRicci (G t) i j (x t)) := by
  unfold linearRicci
  exact FirstOrder.sum (s := Finset.univ) fun a =>
    (h.gamma_deriv a a i j).sub (h.gamma_deriv j a i a)

theorem NearFlat.gamma_square (i j : I) :
    (fun t => ∑ a, ∑ m,
      (coordinateChristoffel (toTensor (G t)) (x t) a a m *
        coordinateChristoffel (toTensor (G t)) (x t) m i j -
       coordinateChristoffel (toTensor (G t)) (x t) a j m *
        coordinateChristoffel (toTensor (G t)) (x t) m i a)) =O[l] sqScale b := by
  exact order_sum (s := Finset.univ) fun a => order_sum (s := Finset.univ) fun m =>
    ((h.gamma_order a a m).mul (h.gamma_order m i j)).sub
      ((h.gamma_order a j m).mul (h.gamma_order m i a))

omit h in
theorem add_error {u v w : T → ℝ} (hu : FirstOrder l b u v) (hw : w =O[l] sqScale b) :
    FirstOrder l b (fun t => u t + w t) v := by
  simpa only [add_zero] using hu.add (FirstOrder.remainder hw)

theorem NearFlat.ricci (i j : I) :
    FirstOrder l b (fun t => coordinateRicci (toTensor (G t)) (x t) i j)
      (fun t => linearRicci (G t) i j (x t)) := by
  unfold coordinateRicci
  exact add_error (h.contracted_gamma i j) (h.gamma_square i j)


theorem NearFlat.scalar_curvature :
    FirstOrder l b (fun t => coordinateScalarCurvature (toTensor (G t)) (x t))
      (fun t => linearScalar (G t) (x t)) := by
  have he (i j : I) := (h.ricci i j).coeff h.small (h.inverse_difference i j)
  have h₁ (i : I) := FirstOrder.sum (s := Finset.univ) (he i)
  apply (FirstOrder.sum (s := Finset.univ) h₁).congr (EventuallyEq.refl _ _)
  intro t
  rw [←flat_ricci_contract (h.metric t)]
  exact Finset.sum_congr rfl fun i _ => row_apply i _

theorem NearFlat.energy_expansion :
    FirstOrder l b (fun t => 2 * energyDensity (toTensor (G t)) (toTensor (K t)) (x t))
      (fun t => linearScalar (G t) (x t)) := by
  have h₁ := h.scalar_curvature.add (FirstOrder.remainder (h.trace_order.mul h.trace_order))
  have h₂ := h₁.sub (FirstOrder.remainder h.form_square)
  apply h₂.congr _ (fun _ => by simp)
  filter_upwards with t
  unfold energyDensity
  ring

end JSPPenrose.RestCorrection
