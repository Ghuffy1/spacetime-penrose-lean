import JSPPenrose.MeanKernel

/-! Differentiate a compact average in its scale, including at the center scale zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Mean
open Twist SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 105000

local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
local notation "G" => Develop.Form SpatialPoint

variable {x y z v : E} {t r : ℝ}

variable {w k : E → ℝ} (J : E ≃L[ℝ] E)

def sample (J : E ≃L[ℝ] E) (x : E) (t : ℝ) (y : E) := x + t • J y

def average (k w : E → ℝ) (J : E ≃L[ℝ] E) (x : E) (t : ℝ) :=
  ∫ y, k y * w (sample J x t y)

def rate (k w : E → ℝ) (J : E ≃L[ℝ] E) (x : E) (t : ℝ) :=
  ∫ y, k y * fderiv ℝ w (sample J x t y) (J y)

lemma sample_cont (x : E) (t : ℝ) : Continuous (sample J x t) :=
  by unfold sample; fun_prop

lemma average_zero (w : E → ℝ) (x : E) : average kernel w J x 0 = mass * w x := by
  simp only [average,sample,zero_smul,add_zero,integral_mul_const,mass]

lemma average_diff (hk : Continuous k) (hc : HasCompactSupport k)
    (hw : ContDiff ℝ ∞ w) (x : E) (t : ℝ) :
    HasDerivAt (average k w J x) (rate k w J x t) t := by
  let F (s : ℝ) (y : E) := k y * w (sample J x s y)
  let D (s : ℝ) (y : E) := k y * fderiv ℝ w (sample J x s y) (J y)
  have hF (s : ℝ) : Continuous (F s) := hk.mul (hw.continuous.comp (sample_cont J x s))
  have hp : Continuous (fun p : ℝ × E => sample J x p.1 p.2) := by
    unfold sample
    fun_prop
  have hh : Continuous (fun p : ℝ × E => D p.1 p.2) :=
    (hk.comp continuous_snd).mul (((hw.continuous_fderiv (by simp)).comp
      hp).clm_apply
        (J.continuous.comp continuous_snd))
  have hD : Continuous (D t) := hk.mul (((hw.continuous_fderiv (by simp)).comp
    (sample_cont J x t)).clm_apply J.continuous)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod hc).exists_bound_of_continuousOn
    hh.continuousOn
  let b := (tsupport k).indicator (fun _ => C)
  have hb : Integrable b := (integrableOn_const hc.measure_lt_top.ne).integrable_indicator
    hc.measurableSet
  have H (y : E) (s : ℝ) (hs : s ∈ closedBall t 1) : ‖D s y‖ ≤ b y := by
    by_cases hy : y ∈ tsupport k
    · rw [show b y = C from indicator_of_mem hy _]
      exact hC (s,y) ⟨hs,hy⟩
    dsimp only [D]
    rw [show b y = 0 from indicator_of_notMem hy _,image_eq_zero_of_notMem_tsupport hy,
      zero_mul,norm_zero]
  have hd (y : E) (s : ℝ) : HasDerivAt (fun a => F a y) (D s y) s := by
    have h : HasDerivAt (fun a : ℝ => sample J x a y) (J y) s := by
      simpa only [sample,one_smul] using!
        (((hasDerivAt_id' s).smul_const (J y)).const_add x)
    exact (((hw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h).const_mul (k y))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D) (bound := b)
    (closedBall_mem_nhds t zero_lt_one) (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).integrable_of_hasCompactSupport (hc.mul_right (f' := fun y => w (sample J x t y))))
    hD.aestronglyMeasurable (Eventually.of_forall H) hb
    (Eventually.of_forall fun y s _ => hd y s)).2

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
