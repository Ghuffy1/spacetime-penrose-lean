import JSPPenrose.TailOrders
import JSPPenrose.BoostLeadingCharges

/-! Changes of the linear flux integrands caused by faster decaying fields. -/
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


variable {A G H L : Field}

theorem partial_order (ha : Regular A) (hd : TensorDecay 1 2 (toTensor A)) (k i j : I) :
    TailOrder 3 (∂ₑ k (A i j)) := by
  obtain ⟨C,hc,r,_,h⟩ := (tensorDecay_iff_coordinatePartial (by decide : 1 ≤ 2) 2
    (toTensor A) 0 (fun _ _ => (ha.tensor.of_le (by simp)).contDiffAt)).mp hd
  refine ⟨C,hc.le,max 1 r,le_max_left _ _,?_⟩
  intro x hx
  have ht := h 1 le_rfl x ((le_max_right _ _).trans_lt hx) ![k] i j
  change |∂ₑ k (A i j) x| ≤ C * ‖x‖ ^ (-(2+((1:ℕ):ℝ))) at ht
  norm_num [Real.norm_eq_abs] at ht ⊢
  exact ht

theorem entry_order (hh : Regular H) (hd : TensorDecay 0 3 (toTensor H)) (i j : I) :
    TailOrder 3 (H i j) := by
  obtain ⟨C,hc,r,_,h⟩ := (tensorDecay_iff_coordinatePartial (by decide : 0 ≤ 2) 3
    (toTensor H) 0 (fun _ _ => (hh.tensor.of_le (by simp)).contDiffAt)).mp hd
  refine ⟨C,hc.le,max 1 r,le_max_left _ _,?_⟩
  intro x hx
  have ht := h 0 le_rfl x ((le_max_right _ _).trans_lt hx) ![] i j
  change |H i j x| ≤ C * ‖x‖ ^ (-(3+((0:ℕ):ℝ))) at ht
  simpa [Real.norm_eq_abs] using ht

theorem flat_energy_error (ha : Regular A) (hg : Regular G)
    (hd : TensorDecay 1 2 (toTensor (A-G))) :
    TailOrder 3 (fun x => energyFluxIntegrand (toTensor (restore A)) x -
      energyFluxIntegrand (toTensor G) x) := by
  have ho := partial_order (ha.minus hg) hd
  have ht i j := ((ho j i j).sub (ho i j j)).radial i
  apply (TailOrder.sum (u := Finset.univ)
    (fun i => TailOrder.sum (u := Finset.univ) (ht i))).agree
  intro x
  rw [energyFluxIntegrand,energyFluxIntegrand,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [toTensor,Matrix.of_apply,Pi.sub_apply]
  rw [restore_deriv ha,restore_deriv ha]
  change (∂ₑ j (fun y => A i j y - G i j y) x -
    ∂ₑ i (fun y => A j j y - G j j y) x) * _ = _
  rw [part_sub (ha i j) (hg i j),part_sub (ha j j) (hg j j)]
  ring

theorem flat_momentum_error (hh : Regular H) (hl : Regular L)
    (hd : TensorDecay 0 3 (toTensor (H-L))) (i : I) :
    TailOrder 3 (fun x => radialContraction (fluxRows H i) x -
      radialContraction (fluxRows L i) x) := by
  have ho := entry_order (hh.minus hl) hd
  have hu := TailOrder.sum (u := Finset.univ) (fun j => ho j j)
  have hv j := ((ho i j).sub (hu.scale ((1:CovariantTensor) i j))).radial j
  apply (TailOrder.sum (u := Finset.univ) hv).agree
  intro x
  rw [radialContraction,radialContraction,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j <;>
    simp [fluxRows,traceChange,traceFlat,Matrix.one_apply,hij,Finset.sum_sub_distrib] <;> ring

end JSPPenrose.RestCorrection
