import JSPPenrose.ExteriorTensorRate
import JSPPenrose.ComponentwiseDecay

/-! A first-order tensor decay estimate upgrades to the full second order using entrywise second partial derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology

theorem tensor_second_order {g : TensorField} {q : ℝ}
    (hg : ∀ᶠ y in cocompact SpatialPoint, ContDiffAt ℝ 2 g y)
    (h : TensorDecay 1 q (fun y => g y - 1))
    (hd : ∀ i j k l, EndSmall (q+2) (partialD k (partialD l (fun y => g y i j)))) :
    TensorDecay 2 q (fun y => g y - 1) := by
  have he := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun k => eventually_all.mpr fun l => small_bound (hd i j k l)
  obtain ⟨K,hK,reg⟩ := mem_cocompact.mp (hg.and he)
  obtain ⟨s,hs,hb⟩ := hK.isBounded.exists_pos_norm_le
  have out (x : SpatialPoint) (hx : s < ‖x‖) := reg (show x ∉ K from fun a => (hb x a).not_gt hx)
  have hc (x : SpatialPoint) (hx : s < ‖x‖) : ContDiffAt ℝ 2 (fun y => g y - 1) x :=
    (out x hx).1.sub contDiffAt_const
  obtain ⟨C,hC,R,_,bd⟩ := (tensorDecay_iff_coordinatePartial (by norm_num : 1 ≤ 2) q _ s hc).mp h
  apply (tensorDecay_iff_coordinatePartial le_rfl q _ s hc).mpr
  refine ⟨max C 1,hC.trans_le (le_max_left _ _),max s R,hs.trans_le (le_max_left _ _),?_⟩
  intro m hm x hx axes i j
  obtain ⟨ha,hr⟩ := max_lt_iff.mp hx
  by_cases h₁ : m ≤ 1
  · exact (bd m h₁ x hr axes i j).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity))
  obtain rfl : m = 2 := by omega
  have hb' := (out x ha).2 i j (axes 0) (axes 1)
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (le_max_right C 1))
  have eq : partialDerivative (axes 1) (fun y => (g y - 1) i j) =
      partialDerivative (axes 1) (fun y => g y i j) := by
    funext y
    change fderiv ℝ (fun y => g y i j - (1:CovariantTensor) i j) y _ = _
    rw [fderiv_sub_const]
    rfl
  simp only [coordinatePartial,Fin.tail,Fin.succ_zero_eq_one,eq,Nat.cast_ofNat]
  exact hb'

end JSPPenrose.FixedProfileJet.Exterior
