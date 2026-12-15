import JSPPenrose.TwistInterior
import JSPPenrose.BendCutoff

/-! A smooth reciprocal cutoff with uniform logarithmic derivative control. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

variable {η : X → ℝ} {a : ℝ}

def rise (a t : ℝ) := Real.smoothTransition (t / a - 1)

def inverseRise (a t : ℝ) := rise a t / t

variable {t : ℝ}

lemma rise_range (a t : ℝ) : rise a t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

lemma rise_smooth (a : ℝ) : ContDiff ℝ ∞ (rise a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const a).sub contDiff_const)

lemma rise_zero (ha : 0 < a) (ht : t < a) : rise a =ᶠ[𝓝 t] fun _ => 0 := by
  filter_upwards [gt_mem_nhds ht] with y hy
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one ha).mpr hy.le))

lemma rise_one (ha : 0 < a) (ht : 2 * a < t) : rise a =ᶠ[𝓝 t] fun _ => 1 := by
  filter_upwards [lt_mem_nhds ht] with y hy
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le,le_div_iff₀ ha]
  linarith only [hy]

lemma inverse_zero (ha : 0 < a) (ht : t < a) :
    inverseRise a =ᶠ[𝓝 t] fun _ => 0 :=
  (rise_zero ha ht).mono fun y hy => by rw [inverseRise,hy,zero_div]

lemma inverse_smooth (ha : 0 < a) : ContDiff ℝ ∞ (inverseRise a) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases h : t = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (inverse_zero ha (h.symm ▸ ha))
  exact (rise_smooth a).contDiffAt.div contDiffAt_id h

lemma deriv_inverse (a : ℝ) (ht : t ≠ 0) :
    deriv (inverseRise a) t = (deriv (rise a) t * t - rise a t) / t^2 := by
  have h := ((rise_smooth a).differentiable (by simp) t).hasDerivAt
  have he := (h.div (hasDerivAt_id' t) ht).deriv
  rw [mul_one] at he
  exact he

lemma deriv_bound : ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ, 0 < a → ∀ t : ℝ,
    |t * deriv (rise a) t| ≤ B := by
  obtain ⟨C,hC,hb⟩ := RestCorrection.transition_bound
  refine ⟨2*C,by positivity,?_⟩
  intro a ha t
  by_cases h : t < a
  · rw [(rise_zero ha h).deriv_eq,deriv_const',mul_zero,abs_zero]
    positivity
  by_cases ht : 2 * a < t
  · rw [(rise_one ha ht).deriv_eq,deriv_const',mul_zero,abs_zero]
    positivity
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have he : deriv (rise a) t = deriv Real.smoothTransition (t/a-1) * (1 / a) :=
    ((hs.differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id' t).div_const a).sub_const 1)).deriv
  have h0 : 0 < t := ha.trans_le (le_of_not_gt h)
  rw [he,mul_left_comm,← mul_div_assoc,mul_one,abs_mul,abs_of_pos (div_pos h0 ha)]
  exact (mul_le_mul (hb _) ((div_le_iff₀ ha).mpr (le_of_not_gt ht))
    (div_pos h0 ha).le hC.le).trans (by rw [mul_comm])

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
