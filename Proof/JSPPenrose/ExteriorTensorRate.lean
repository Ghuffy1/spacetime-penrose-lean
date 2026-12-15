import JSPPenrose.ExteriorSlopeCoefficient
import JSPPenrose.ExteriorSmallChain

/-! Converting entrywise scaled limits into a first-order tensor decay assertion in the Euclidean end norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology

theorem small_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} {f : SpatialPoint → E} (h : EndSmall p f) :
    ∀ᶠ y in cocompact SpatialPoint, ‖f y‖ ≤ radial p y := by
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0,
    (small_iff.mp h).eventually (gt_mem_nhds zero_lt_one)] with y hy hh
  rw [radial,Real.rpow_neg hy.le,← one_div,le_div_iff₀ (Real.rpow_pos_of_pos hy p),mul_comm]
  exact le_of_lt hh

theorem tensor_first_order {g : TensorField} {q : ℝ}
    (hd : ∀ᶠ y in cocompact SpatialPoint, DifferentiableAt ℝ g y)
    (hv : ∀ i j, EndSmall q (fun y => g y i j - (1:CovariantTensor) i j))
    (he : ∀ i j k, EndSmall (q+1) (partialD k (fun y => g y i j))) :
    TensorDecay 1 q (fun y => g y - 1) := by
  have h₁ := eventually_all.mpr fun i => eventually_all.mpr fun j => small_bound (hv i j)
  have h₂ := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun k => small_bound (he i j k)
  obtain ⟨K,hK,reg⟩ := mem_cocompact.mp (hd.and (h₁.and h₂))
  obtain ⟨s,hs,hb⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨3,by norm_num,s,hs,?_⟩
  intro n hn y hy
  obtain ⟨hg,hu,hw⟩ := reg (show y ∉ K from fun h => hy.not_ge (hb y h))
  interval_cases n
  · simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero]
    have ha := (radial_pos q (hs.trans hy)).le
    have h : ‖g y - 1‖ ≤ radial q y := (Matrix.norm_le_iff ha).mpr hu
    exact h.trans (le_mul_of_one_le_left ha (by norm_num : (1:ℝ) ≤ 3))
  · simp only [norm_iteratedFDeriv_one,Nat.cast_one,fderiv_sub_const]
    have ha := (radial_pos (q+1) (hs.trans hy)).le
    apply derivative_directions ha
    intro k
    refine (Matrix.norm_le_iff ha).mpr fun i j => ?_
    rw [← tensorPartialDerivative_eq_fderiv hg]
    exact hw i j k

end JSPPenrose.FixedProfileJet.Exterior
