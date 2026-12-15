import JSPPenrose.SegmentScalar

/-! From rowwise double divergence to a symmetric stress with the given divergence. Mixed partials cancel after interchanging the contracted indices. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

def liftStress (A : I → Field) (i j : I) (x : E) : ℝ :=
  ∑ k, (∂ₑ k (A i j k) x + ∂ₑ k (A j i k) x - ∂ₑ k (A k i j) x)

variable {A : I → Field}

theorem lift_symmetric (h : ∀ i, Symmetric (A i)) : Symmetric (liftStress A) := by
  intro i j
  funext x
  apply Finset.sum_congr rfl
  intro k _
  rw [h k i j,add_comm]

theorem lift_smooth (h : ∀ i, Regular (A i)) : Regular (liftStress A) := by
  intro i j
  exact ContDiff.sum fun k _ => ((smooth_partial (h i j k) k).add
    (smooth_partial (h j i k) k)).sub (smooth_partial (h k i j) k)

theorem part_off {f : E → ℝ} {K : Set E} {x : E} (h : tsupport f ⊆ K)
    (hx : x ∉ K) (i : I) : ∂ₑ i f x = 0 := by
  have he : fderiv ℝ f x = 0 := by
    by_contra hh
    exact hx (h (tsupport_fderiv_subset ℝ (subset_tsupport _ hh)))
  simp [partialDerivative,he]

theorem lift_local {K : Set E} (hc : IsClosed K) (h : ∀ i, Localized (A i) K) :
    Localized (liftStress A) K := by
  intro i j
  refine closure_minimal ?_ hc
  intro x hx
  by_contra he
  apply hx
  have hv (a b c k : I) := part_off (h a b c) he k
  simp [liftStress,hv]

theorem lift_div (h : ∀ i, Regular (A i)) (i : I) (x : E) :
    (∑ j, ∂ₑ j (liftStress A i j) x) = doubleDiv (A i) x := by
  have ht (j : I) : ∂ₑ j (liftStress A i j) x =
      ∑ k, (∂ₑ j (∂ₑ k (A i j k)) x + ∂ₑ j (∂ₑ k (A j i k)) x -
        ∂ₑ j (∂ₑ k (A k i j)) x) := by
    let F := fun k z => ∂ₑ k (A i j k) z + ∂ₑ k (A j i k) z - ∂ₑ k (A k i j) z
    have hf (k : I) : ContDiff ℝ ∞ (F k) := ((smooth_partial (h i j k) k).add
      (smooth_partial (h j i k) k)).sub (smooth_partial (h k i j) k)
    change ∂ₑ j (fun z => ∑ k, F k z) x = _
    rw [part_sum hf]
    apply Finset.sum_congr rfl
    intro k _
    have ha := smooth_partial (h i j k) k
    have hb := smooth_partial (h j i k) k
    unfold F
    rw [part_sub (ha.add hb) (smooth_partial (h k i j) k),part_add ha hb]
  have swap : (∑ j, ∑ k, ∂ₑ j (∂ₑ k (A j i k)) x) =
      ∑ j, ∑ k, ∂ₑ j (∂ₑ k (A k i j)) x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      part_symm (h j i k) j k x
  simp_rw [ht,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [swap,add_sub_cancel_right]
  rfl

end JSPPenrose.RestCorrection
