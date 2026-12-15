import JSPPenrose.ExteriorIntegralControl

/-! The uniform cost estimate implies absolute integrability on a full exterior region. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open MeasureTheory DeGiorgi

variable {f : SpatialPoint → ℝ} {V : SpatialPoint → CartesianPoint} {a k d : ℝ}

theorem ExteriorBound.integrable (h : ExteriorBound f V a k d)
    (hf : ContinuousOn f {x | a ≤ ‖x‖}) :
    IntegrableOn f {x | 2*a < ‖x‖} := by
  let T := {x : SpatialPoint | 2*a < ‖x‖}
  have ht : MeasurableSet T := (isOpen_lt continuous_const continuous_norm).measurableSet
  let S := fun R : ℝ => closedBall (0:SpatialPoint) R
  have ms (R : ℝ) : MeasurableSet (S R) := measurableSet_closedBall
  have cover : AECover (volume.restrict T) atTop S := by
    refine ⟨Eventually.of_forall ?_,ms⟩
    intro x
    filter_upwards [eventually_ge_atTop ‖x‖] with R hr
    simpa only [S,mem_closedBall,dist_zero_right] using hr
  have ha := zero_lt_one.trans h.large
  have localInt (R : ℝ) : IntegrableOn f (S R ∩ T) := by
    have hk := (isCompact_closedBall (0:SpatialPoint) R).inter_right
      (isClosed_le (continuous_const (y:=a)) continuous_norm)
    refine (ContinuousOn.integrableOn_compact hk (hf.mono inter_subset_right)).mono_set ?_
    intro x hx
    have hh : 2*a < ‖x‖ := hx.2
    exact ⟨hx.1,show a ≤ ‖x‖ by linarith only [ha,hh]⟩
  obtain ⟨K,_,hK⟩ := scaled_window_bound
  apply cover.integrable_of_integral_norm_bounded (∫ x, expense k K d x)
  · intro R
    rw [IntegrableOn,Measure.restrict_restrict (ms R)]
    exact localInt R
  filter_upwards [eventually_ge_atTop a] with R hr
  rw [Measure.restrict_restrict (ms R)]
  obtain ⟨hi,he⟩ := h.control_integrable hr K
  have hn : 0 ≤ᵐ[volume] control a R k K d V :=
    Eventually.of_forall fun x => (mul_nonneg (sq_nonneg _) (abs_nonneg _)).trans
      (h.pointwise hr (hK a R ha hr) x)
  rw [← he]
  apply le_trans _ (setIntegral_le_integral (s:=S R ∩ T) hi hn)
  apply setIntegral_mono_on (localInt R).norm hi.integrableOn ((ms R).inter ht)
  intro y hy
  have hu : ‖y‖ ≤ R := by simpa only [S,mem_closedBall,dist_zero_right] using hy.1
  have hl : 2*a < ‖y‖ := hy.2
  simpa only [window_plateau ha hl.le hu,one_pow,one_mul,Real.norm_eq_abs] using
    (h.pointwise hr (hK a R ha hr) y)

end JSPPenrose.FixedProfileJet.Exterior
