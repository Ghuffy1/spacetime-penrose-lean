import JSPPenrose.ExteriorSlopeFar
import JSPPenrose.ExteriorSlowRadius

/-! Iterate the unit-ball estimate twice. Exponential smallness of the first field and its slope suppresses the Hessian contribution of capillarity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {d : SpatialPoint → ℝ} {D : Parameters} {U : Fields}

theorem FieldRates.hessian_step (h : FieldRates (fun _ => 0) D U) {p : ℝ}
    (hp : 0 < p) (hf : EndSmall p U.f)
    (hv : ∀ i, EndSmall (3/2+p) (partialD i U.f))
    (hh : ∀ i j, EndSmall p (fun x => Exterior.hess U.f x i j)) (i j : SpatialIndex) :
    EndSmall (3/2+p) (fun x => Exterior.hess U.f x i j) := by
  have hd := h.solves.mono (fun x hx => hx.first.differentiableAt (by norm_num))
  have hc (k) := h.solves.mono (fun x hx => first_component_regular hx.first k)
  have hv' k := (hv k).instant ((hc k).mono fun x hx => hx.differentiableAt (by norm_num))
  have hl := h.first (hf.instant hd) hv' (fun a b => (hh a b).instant (h.hess a b).diff) j
  exact (h.slope_end.unit_gain (by positivity) (hc j) (hv j) hl.value).axis i

theorem FieldRates.hessian_fast (h : FieldRates (fun _ => 0) D U)
    (hf : ∀ p, EndSmall p U.f) (hv : ∀ p i, EndSmall p (partialD i U.f))
    (i j : SpatialIndex) :
    EndSmall (9/2) (fun x => Exterior.hess U.f x i j) := by
  have h₁ := h.hessian_step (by norm_num : (0:ℝ) < 3/2)
    (hf _) (hv _) (fun a b => (h.hess a b).value)
  rw [show (3:ℝ)/2+3/2 = 3 by norm_num] at h₁
  rw [show (9:ℝ)/2 = 3/2+3 by norm_num]
  exact h.hessian_step (by norm_num) (hf _) (hv _) h₁ i j

theorem FieldRates.fast_scales (h : FieldRates (fun _ => 0) D U)
    (hf : ∀ p, EndSmall p U.f) (hv : ∀ p i, EndSmall p (partialD i U.f))
    (hd : ∀ᶠ x in cocompact SpatialPoint, |d x| ≤ ‖x‖) :
    SlowRate d 3 U.f ∧ ∀ i, SlowRate d 3 (partialD i U.f) := by
  have hc (k) := h.solves.mono (fun x hx => first_component_regular hx.first k)
  refine ⟨SlowRate.radial (hf _) hd (h.solves.mono fun x hx =>
    hx.first.differentiableAt (by norm_num)) (hv _),fun i =>
    SlowRate.radial (hv _ i) hd ((hc i).mono fun x hx => hx.differentiableAt (by norm_num)) ?_⟩
  exact fun j => (h.hessian_fast hf hv j i).lower (by norm_num)

end JSPPenrose.FixedProfileJet.Exterior
