import JSPPenrose.BoostPotential

/-! Zero net flux of the antisymmetric contribution to boosted momentum. -/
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


def drift (p : E) (f : E → ℝ) (x : E) : ℝ := ∑ j, p j * ∂ₑ j f x

def skew (p : E) (f : E → ℝ) (i : I) (x : E) : CartesianPoint := fun j =>
  (1:CovariantTensor) i j * drift p f x - p j * ∂ₑ i f x

variable {f : E → ℝ} (p : E) (hf : ContDiff ℝ ∞ f)
include hf

theorem drift_smooth : ContDiff ℝ ∞ (drift p f) :=
  ContDiff.sum fun j _ => contDiff_const.mul (smooth_partial hf j)

theorem skew_smooth (i : I) : ContDiff ℝ ∞ (skew p f i) :=
  contDiff_pi.mpr fun _ => (contDiff_const.mul (drift_smooth p hf)).sub
    (contDiff_const.mul (smooth_partial hf i))

theorem drift_deriv (i : I) (x : E) : ∂ₑ i (drift p f) x =
    ∑ j, p j * ∂ₑ j (∂ₑ i f) x := by
  unfold drift
  rw [part_sum (s := Finset.univ) (F := fun j z => p j * ∂ₑ j f z)
    (fun j => contDiff_const.mul (smooth_partial hf j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [part_const_mul (smooth_partial hf j),part_symm hf i j]

theorem skew_divergence (i : I) : spatialDivergence (skew p f i) = fun _ => 0 := by
  funext x
  rw [divergence_rows (skew_smooth p hf i)]
  have ht (j : I) :
      ∂ₑ j (fun y => skew p f i y j) x =
      (1:CovariantTensor) i j * ∂ₑ j (drift p f) x - p j * ∂ₑ j (∂ₑ i f) x := by
    unfold skew
    rw [part_sub (contDiff_const.mul (drift_smooth p hf))
      (contDiff_const.mul (smooth_partial hf i)),part_const_mul (drift_smooth p hf),
      part_const_mul (smooth_partial hf i)]
  simp_rw [ht]
  rw [Finset.sum_sub_distrib,row_apply i (fun j => ∂ₑ j (drift p f) x),drift_deriv p hf,
    sub_self]

theorem skew_limit (i : I) :
    Tendsto (fun r => coordinateSphereIntegral r (radialContraction (skew p f i))) atTop
      (𝓝 0) := by
  have hi : Integrable (spatialDivergence (skew p f i)) := by
    rw [skew_divergence p hf]
    exact integrable_zero _ _ _
  have hk := whole_space_flux (skew_smooth p hf i) hi
  rwa [skew_divergence p hf,integral_zero] at hk

end JSPPenrose.RestCorrection
