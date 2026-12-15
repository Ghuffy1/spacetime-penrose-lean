import JSPPenrose.BoostLeadingFields

/-! Exact radial components of the two leading fluxes on the exterior. -/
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


variable (b : Boost)

theorem Boost.leading_energy (x : E) (hx : 3 < ‖x‖) (i : I) :
    energyFluxVector (toTensor b.leadingMetric) x i =
      4 * b.m * b.γ^2 * b.field x i := by
  have ht (a i j : I) : ∂ₑ a (fun z => toTensor b.leadingMetric z i j) x =
      2*b.m*b.shape i j * (-(b.potential x ^ 3) * b.axis a x) := by
    change ∂ₑ a (fun z => 2*b.m*b.shape i j * b.potential z) x = _
    rw [part_const_mul b.regular,b.potential_partial x hx]
  rw [energyFluxVector,b.field_entry]
  simp_rw [ht]
  calc
    _ = 2*b.m*b.potential x ^ 3 *
        ((∑ j, b.shape j j) * b.axis i x - ∑ j, b.shape i j * b.axis j x) := by
      rw [Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [b.shape_trace,b.shape_apply,b.shell,axis]
      ring

theorem Boost.leading_momentum (x : E) (hx : 3 < ‖x‖) (i j : I) :
    fluxRows b.leadingTensor i x j =
      2*b.m*b.γ*b.p i * b.field x j +
      2*b.m*b.γ * skew b.p b.potential i x j := by
  have he : (if i = j then 1 * traceFlat b.leadingTensor x else 0) =
      (1:CovariantTensor) i j * traceFlat b.leadingTensor x := by
    simp [Matrix.one_apply,ite_mul]
  rw [fluxRows,traceChange,he,b.leading_tensor_trace,skew,b.drift_value hx,
    b.potential_partial _ hx,b.field_entry,leadingTensor,shape,b.shell,axis,axis]
  ring

theorem Boost.energy_leading_integrand (x : E) (hx : 3 < ‖x‖) :
    4*b.m*b.γ^2 * radialContraction b.field x =
      energyFluxIntegrand (toTensor b.leadingMetric) x := by
  rw [energyFluxIntegrand_eq_vector,radialContraction,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [b.leading_energy x hx,← mul_assoc]

theorem Boost.momentum_leading_integrand (i : I) (x : E) (hx : 3 < ‖x‖) :
    2*b.m*b.γ*b.p i * radialContraction b.field x +
      2*b.m*b.γ * radialContraction (skew b.p b.potential i) x =
      radialContraction (fluxRows b.leadingTensor i) x := by
  simp only [radialContraction,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [b.leading_momentum x hx]
  ring

end JSPPenrose.RestCorrection
