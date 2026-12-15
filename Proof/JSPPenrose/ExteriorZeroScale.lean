import JSPPenrose.ExteriorScaledBase
import JSPPenrose.ExteriorMetricSecond
import JSPPenrose.ExteriorHessianUpgrade

/-! The ordinary half-order decay supplies all the value estimates before any higher derivative assumption on the metric is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {d : SpatialPoint → ℝ} {D : Parameters} {U : Fields}

theorem RegularEnd.stationary (h : RegularEnd U D (1/2))
    {q : ℝ} (hg : TensorDecay 2 q (fun y => U.g y - 1)) (hq : 1/2 < q) :
    FieldRates (fun _ => 0) D U := by
  obtain ⟨h₁,h₂,h₃⟩ := second_small_metric h hg hq
  have h₄ := h₁.instant (h₃.mono fun _ hx => hx.1)
  have h₅ := (h₂.lower (by norm_num : (3:ℝ)/2 < 5/2)).instant (h₃.mono fun _ hx => hx.2)
  have hv : SlowJet (fun _ => 0) (fun _ => U.state) (flat 0) := by
    refine ⟨h.state,h.solves.mono fun _ hx => hx.state_C1.differentiableAt one_ne_zero,?_⟩
    intro i
    simp
  refine ⟨h.solves,⟨hv,fun i => ?_⟩,scaled_base h h₄ h₅⟩
  have hd := h.derivative i
  rw [show (1:ℝ)/2+1=3/2 by norm_num] at hd
  apply hd.instant
  filter_upwards [h.solves] with x hx
  have hs : ContDiffAt ℝ 2 U.state x :=
    (hx.metric.of_le (by simp)).prodMk (hx.second.prodMk
      (contDiffAt_pi.mpr (fun j => first_component_regular hx.first j)))
  exact ((hs.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

theorem FieldRates.hessian_powers (h : FieldRates (fun _ => 0) D U)
    (hf : ∀ p, EndSmall p U.f) (hv : ∀ p i, EndSmall p (partialD i U.f))
    (p : ℝ) (i j : SpatialIndex) :
    EndSmall p (fun x => Exterior.hess U.f x i j) := by
  have ih (n : ℕ) (u v : SpatialIndex) :
      EndSmall ((n:ℝ) + 3/2) (fun x => Exterior.hess U.f x u v) := by
    induction n generalizing u v with
    | zero => simpa using (h.hess u v).value
    | succ n hyp =>
      have ht := h.hessian_step (by positivity : 0 < (n:ℝ)+3/2) (hf _) (hv _) hyp u v
      apply ht.lower
      push_cast
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt p
  exact (ih n i j).lower (by linarith)

end JSPPenrose.FixedProfileJet.Exterior
