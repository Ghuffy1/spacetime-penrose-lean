import JSPPenrose.ExteriorSmallChain
import JSPPenrose.ExteriorJetControl

/-! Decay of the state and its first coordinate derivatives from the metric and the two scalar estimates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology

structure RegularEnd (U : Fields) (D : Parameters) (p : ℝ) : Prop where
  rate : 0 < p
  solves : ∀ᶠ x in cocompact SpatialPoint, D.Solves U x
  state : Tendsto U.state (cocompact SpatialPoint) (𝓝 (flat 0))
  value : EndSmall p (fun x => U.state x - flat 0)
  derivative : ∀ i, EndSmall (p+1) (fun x => fderiv ℝ U.state x (spatialDirection i))

variable {p q : ℝ}

theorem metric_first_order_small {g : TensorField} (h : TensorDecay 2 q (fun y => g y - 1)) (hp : p < q) :
    EndSmall p (fun y => g y - 1) ∧ EndSmall (p+1) (fderiv ℝ g) := by
  obtain ⟨C,_,R,_,hb⟩ := h
  constructor
  · apply small_of_bound (C:=C) hp
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with x hx
    simpa only [radial,norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] using hb 0 (by decide) x hx
  · apply small_of_bound (C:=C) (add_lt_add_left hp 1)
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with x hx
    simpa only [radial,norm_iteratedFDeriv_one,Nat.cast_one,fderiv_sub_const] using hb 1 (by decide) x hx

theorem regular_end {D : Parameters} {U : Fields} (hp : 0 < p) (hq : p < q)
    (hs : ∀ᶠ x in cocompact SpatialPoint, D.Solves U x)
    (hm : TensorDecay 2 q (fun y => U.g y - 1))
    (hz : EndSmall p U.z) (hf : EndSmall p (grad U.f))
    (hv : EndSmall (p+1) (grad U.z)) (hh : EndSmall (p+1) (hess U.f)) :
    RegularEnd U D p := by
  obtain ⟨a,b⟩ := metric_first_order_small hm hq
  have h : EndSmall p (fun x => U.state x - flat 0) := by
    apply (a.prod (hz.prod hf)).congr
    filter_upwards with x
    exact Prod.ext rfl (Prod.ext (sub_zero _).symm (sub_zero _).symm)
  have h' := (h.zero hp).add_const (flat 0)
  simp only [sub_add_cancel,zero_add] at h'
  refine ⟨hp,hs,h',h,fun i => ?_⟩
  have h₁ : EndSmall (p+1) (fun x => fderiv ℝ U.g x (spatialDirection i)) :=
    b.mono (Eventually.of_forall fun x => (fderiv ℝ U.g x).unit_le_opNorm _ (unit_direction i).le)
  apply (h₁.prod ((hv.component i).prod (hh.row i))).congr
  exact hs.mono fun _ hx => (hx.state_derivative i).symm

end JSPPenrose.FixedProfileJet.Exterior
