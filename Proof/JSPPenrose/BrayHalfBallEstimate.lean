import JSPPenrose.MeanPoincareBall
import JSPPenrose.DeGiorgiLevelStep
import JSPPenrose.EndCompactification

/-! Mean oscillation and Dirichlet energy on Euclidean balls. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}


def energy (U : Set SpatialPoint) (f : SpatialPoint → ℝ) :=
  ∫ x in U, ‖fderiv ℝ f x‖^2

def osc (U : Set SpatialPoint) (f : SpatialPoint → ℝ) (a : ℝ) :=
  ∫ x in U, (f x - a)^2

theorem energy_nn (U : Set SpatialPoint) (f : SpatialPoint → ℝ) :
    0 ≤ energy U f := integral_nonneg (fun _ => sq_nonneg _)

theorem osc_nn (U : Set SpatialPoint) (f : SpatialPoint → ℝ) (a : ℝ) :
    0 ≤ osc U f a := integral_nonneg (fun _ => sq_nonneg _)

theorem integrable_osc (hb : Bornology.IsBounded U) (hf : Continuous f) (a : ℝ) :
    IntegrableOn (fun x => (f x - a)^2) U :=
  (((hf.sub (continuous_const (y:=a))).pow 2).continuousOn.integrableOn_compact
    hb.isCompact_closure).mono_set subset_closure

theorem integrable_energy (hb : Bornology.IsBounded U) (hf : ContDiff ℝ ∞ f) :
    IntegrableOn (fun x => ‖fderiv ℝ f x‖^2) U :=
  (((hf.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact
    hb.isCompact_closure).mono_set subset_closure

theorem energy_mono (hb : Bornology.IsBounded V) (hf : ContDiff ℝ ∞ f) (h : U ⊆ V) :
    energy U f ≤ energy V f :=
  setIntegral_mono_set (integrable_energy hb hf) (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall h)

theorem osc_mono (hb : Bornology.IsBounded V) (hf : Continuous f) (a : ℝ) (h : U ⊆ V) :
    osc U f a ≤ osc V f a :=
  setIntegral_mono_set (integrable_osc hb hf _) (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall h)

theorem ball_constant :
    ∃ C > (0:ℝ), ∀ f : SpatialPoint → ℝ, ContDiff ℝ ∞ f →
      ∀ x : SpatialPoint, ∀ r > (0:ℝ), ∃ a,
        osc (ball x r) f a ≤ C * r^2 * energy (ball x r) f := by
  obtain ⟨C,hC,h⟩ := exists_mean_poincare_ball_constant
  refine ⟨C^2,by positivity,fun f hf x r hr => ?_⟩
  let m := ⨍ y in ball x r, f y
  have hh := h f hf x hr 2 (by norm_num) (by norm_num)
  have hi : MemLp (fun y => f y-m) 2 (volume.restrict (ball x r)) :=
    (memLp_two_iff_integrable_sq
      (hf.continuous.sub continuous_const).aestronglyMeasurable).mpr
      (integrable_osc isBounded_ball hf.continuous m)
  have hj : MemLp (fun y => ‖fderiv ℝ f y‖) 2 (volume.restrict (ball x r)) :=
    (memLp_two_iff_integrable_sq
      (hf.continuous_fderiv (by simp)).norm.aestronglyMeasurable).mpr
      (integrable_energy isBounded_ball hf)
  rw [← eLpNorm_norm _ (hf.continuous_fderiv (by simp)).aestronglyMeasurable] at hh
  have hh' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hj.eLpNorm_ne_top) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hh'
  refine ⟨m,?_⟩
  rw [osc,energy,DeGiorgi.integral_sq_eq_squared_eLpNorm hi,
    DeGiorgi.integral_sq_eq_squared_eLpNorm hj]
  simpa only [mul_pow,mul_assoc] using pow_le_pow_left₀ ENNReal.toReal_nonneg hh' 2

end JSPPenrose.BrayHalf.Shell
