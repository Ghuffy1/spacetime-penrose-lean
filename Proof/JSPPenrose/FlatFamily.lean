import JSPPenrose.TransitionFamily

/-! A fixed compact positive family for all sufficiently small perturbations of the unit metric. -/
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


def flatMetrics : Set CovariantTensor :=
  closedBall 1 (1/20) ∩ {A | ∀ i j, A i j = A j i}

def flatFamily : Set FirstData :=
  flatMetrics ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1)

theorem matrixError_upper (A : CovariantTensor) : matrixError A ≤ 9 * ‖A-1‖ := by
  calc
    _ ≤ ∑ _ : I, ∑ _ : I, ‖A-1‖ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (Matrix.norm_le_iff (norm_nonneg _)).mp (le_refl ‖A-1‖) i j
    _ = _ := by simp [SpatialIndex]; ring

theorem matrixError_lower (A : CovariantTensor) : ‖A-1‖ ≤ matrixError A := by
  apply (Matrix.norm_le_iff (by unfold matrixError; positivity)).mpr
  intro i j
  calc
    _ ≤ ∑ k, |A i k - (1:CovariantTensor) i k| :=
      Finset.single_le_sum (f := fun k => |A i k - (1:CovariantTensor) i k|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum
      (f := fun l => ∑ k, |A l k - (1:CovariantTensor) l k|)
      (by intros; positivity) (Finset.mem_univ i)

theorem flatMetrics_compact : IsCompact flatMetrics := by
  apply (isCompact_closedBall _ _).inter_right
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  exact isClosed_eq (tensorEntryMap i j).continuous (tensorEntryMap j i).continuous

theorem flatFamily_positive : PositiveFamily flatFamily := by
  refine ⟨flatMetrics_compact.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)),
    fun d hd => positive_of_error hd.1.2 ?_⟩
  have h := mem_closedBall.mp hd.1.1
  rw [dist_eq_norm] at h
  linarith [matrixError_upper d.1]

theorem flatFamily_mem {g k : TensorField} {R : ℝ} {x : E}
    (hs : ∀ i j, g x i j = g x j i) (hg : ‖g x - 1‖ ≤ 1/20)
    (hk : ∀ i j, |R * k x i j| ≤ 1)
    (hd : ∀ a i j, |R * ∂ₑ a (fun z => g z i j) x| ≤ 1) :
    firstData R g k x ∈ flatFamily := by
  refine ⟨⟨mem_closedBall.mpr ?_,hs⟩,mem_closedBall.mpr ?_,mem_closedBall.mpr ?_⟩
  · rw [dist_eq_norm]
    exact hg
  · rw [dist_zero_right]
    exact (Matrix.norm_le_iff zero_le_one).mpr hk
  · rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a =>
      (Matrix.norm_le_iff zero_le_one).mpr (hd a)

end JSPPenrose.RestCorrection
