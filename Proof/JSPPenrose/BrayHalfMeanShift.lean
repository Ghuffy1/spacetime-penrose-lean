import JSPPenrose.BrayHalfBallEstimate

/-! Transfer of constants across overlapping subsets. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}


theorem real_pos (hb : Bornology.IsBounded U) (hu : IsOpen U) (hne : U.Nonempty) :
    0 < volume.real U := by
  exact ENNReal.toReal_pos (hu.measure_pos volume hne).ne'
    ((measure_mono subset_closure).trans_lt hb.isCompact_closure.measure_lt_top).ne

theorem means (hb : Bornology.IsBounded U) (hf : Continuous f) (a b : ℝ) :
    volume.real U * (a-b)^2 ≤ 2 * (osc U f a + osc U f b) := by
  have hi := integrable_osc hb hf a
  have hj := integrable_osc hb hf b
  rw [osc,osc, ← integral_add hi hj, ← integral_const_mul,
    ← smul_eq_mul, ← setIntegral_const]
  apply integral_mono (integrable_osc hb (continuous_const (y:=a)) b)
    ((hi.add hj).const_mul _)
  intro x
  change (a - b)^2 ≤ 2 * ((f x - a)^2 + (f x - b)^2)
  nlinarith [sq_nonneg (2*f x - a - b)]

theorem osc_shift (hb : Bornology.IsBounded U) (hf : Continuous f) (a b : ℝ) :
    osc U f a ≤ 2 * (osc U f b + volume.real U * (a-b)^2) := by
  have hi := integrable_osc hb hf b
  have hj := integrable_osc hb (continuous_const (y:=a)) b
  rw [osc,osc,← smul_eq_mul (volume.real U), ← setIntegral_const,
    ← integral_add hi hj, ← integral_const_mul]
  apply integral_mono (integrable_osc hb hf a) ((hi.add hj).const_mul _)
  intro x
  change (f x - a)^2 ≤ 2 * ((f x - b)^2 + (a - b)^2)
  nlinarith [sq_nonneg (f x + a - 2*b)]

theorem osc_union (hb : Bornology.IsBounded U) (hc : Bornology.IsBounded V)
    (hu : MeasurableSet U) (hf : Continuous f) (a : ℝ) :
    osc (U ∪ V) f a ≤ osc U f a + osc V f a := by
  have h := osc_mono hc hf a (show (U ∪ V) \ U ⊆ V by grind)
  unfold osc at *
  rw [setIntegral_sdiff hu (integrable_osc (hb.union hc) hf a) subset_union_left] at h
  linarith

theorem mean_shift (hu : Bornology.IsBounded U) (hv : Bornology.IsBounded V)
    (hp : 0 < volume.real (U ∩ V)) (hf : Continuous f) (a b : ℝ) :
    (a-b)^2 ≤ 2 / volume.real (U ∩ V) * (osc U f a + osc V f b) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
  exact (means (hu.subset inter_subset_left) hf a b).trans
    (mul_le_mul_of_nonneg_left (add_le_add
      (osc_mono hu hf a inter_subset_left) (osc_mono hv hf b inter_subset_right)) (by norm_num))

end JSPPenrose.BrayHalf.Shell
