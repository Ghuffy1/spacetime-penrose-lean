import JSPPenrose.SeamJetBasics
import JSPPenrose.SeamMomentumFacts
import JSPPenrose.SeamCompactMargins
import JSPPenrose.FullMetricRecovery


/-!
A fixed outer cutoff of the full metric difference preserves the joined
side and gives exact reference recovery near the positive endpoint.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Elementwise

def fullCutoffDifference (difference : TensorField) (left right : ℝ) : TensorField :=
  fun point => CollarConstraint.gaussianMomentumCutoff left right (point 0) • difference point

def fullCutoffJoined (reference difference : TensorField) (left right : ℝ) : TensorField :=
  fun point => reference point + (point 0) • fullCutoffDifference difference left right point

theorem fullCutoffDifference_contDiff (difference : TensorField)
    (hsmooth : ContDiff ℝ ∞ difference) (left right : ℝ) :
    ContDiff ℝ ∞ (fullCutoffDifference difference left right) :=
  ((CollarConstraint.gaussianMomentumCutoff_smooth left right).comp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).contDiff).smul hsmooth

theorem fullCutoffJoined_contDiff (reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (left right : ℝ) : ContDiff ℝ ∞ (fullCutoffJoined reference difference left right) :=
  hreference.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).contDiff.smul
    (fullCutoffDifference_contDiff difference hdifference left right))

theorem fullCutoffDifference_symmetric (difference : TensorField)
    (hsymmetric : ∀ point first second, difference point first second = difference point second first)
    (left right : ℝ) (point : SpatialPoint) (first second : SpatialIndex) :
    fullCutoffDifference difference left right point first second =
      fullCutoffDifference difference left right point second first := by
  simp only [fullCutoffDifference, Matrix.smul_apply, smul_eq_mul, hsymmetric point first second]

theorem fullCutoffJoined_symmetric (reference difference : TensorField)
    (hreference : ∀ point first second, reference point first second = reference point second first)
    (hdifference : ∀ point first second, difference point first second = difference point second first)
    (left right : ℝ) (point : SpatialPoint) (first second : SpatialIndex) :
    fullCutoffJoined reference difference left right point first second =
      fullCutoffJoined reference difference left right point second first := by
  simp only [fullCutoffJoined, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    hreference point first second, fullCutoffDifference_symmetric difference hdifference left right point first second]

theorem fullCutoffJoined_positive (reference difference joined : TensorField)
    (hequality : ∀ point : SpatialPoint, joined point = reference point + (point 0) • difference point)
    (hreference : ∀ point, (reference point).PosDef) (hjoined : ∀ point, (joined point).PosDef)
    (left right : ℝ) (point : SpatialPoint) :
    (fullCutoffJoined reference difference left right point).PosDef := by
  let weight := CollarConstraint.gaussianMomentumCutoff left right (point 0)
  have hrange := CollarConstraint.gaussianMomentumCutoff_range left right (point 0)
  have hformula : fullCutoffJoined reference difference left right point =
      (1 - weight) • reference point + weight • joined point := by
    rw [hequality]
    ext first second
    simp only [fullCutoffJoined, fullCutoffDifference, weight,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hformula]
  by_cases hone : weight = 1
  · simpa only [hone, sub_self, zero_smul, one_smul, zero_add] using hjoined point
  · have hfirst := (hreference point).smul (sub_pos.mpr (lt_of_le_of_ne hrange.2 hone))
    exact hfirst.add_posSemidef ((hjoined point).posSemidef.smul hrange.1)

theorem fullCutoffDifference_germ (difference : TensorField)
    (left right : ℝ) (hleft : 0 < left) (horder : left < right)
    (point : SpatialPoint) (htime : point 0 ≤ 0) :
    fullCutoffDifference difference left right =ᶠ[𝓝 point] difference := by
  have hnear : ∀ᶠ other : SpatialPoint in 𝓝 point, other 0 < left :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous.continuousAt.eventually_lt
      continuousAt_const (htime.trans_lt hleft)
  filter_upwards [hnear] with other hother
  simp only [fullCutoffDifference, CollarConstraint.gaussianMomentumCutoff_eq_one horder hother.le, one_smul]

theorem fullCutoffJoined_germ (reference difference joined : TensorField)
    (hequality : ∀ point : SpatialPoint, joined point = reference point + (point 0) • difference point)
    (left right : ℝ) (hleft : 0 < left) (horder : left < right)
    (point : SpatialPoint) (htime : point 0 ≤ 0) :
    fullCutoffJoined reference difference left right =ᶠ[𝓝 point] joined := by
  filter_upwards [fullCutoffDifference_germ difference left right hleft horder point htime]
    with other hother
  simp only [fullCutoffJoined, hother, ← hequality other]

theorem fullCutoffDifference_zero_germ (difference : TensorField)
    (left right : ℝ) (horder : left < right) (point : SpatialPoint) (htime : right < point 0) :
    fullCutoffDifference difference left right =ᶠ[𝓝 point] (fun _ => 0) := by
  have hnear : ∀ᶠ other : SpatialPoint in 𝓝 point, right < other 0 :=
    continuousAt_const.eventually_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous.continuousAt htime
  filter_upwards [hnear] with other hother
  simp only [fullCutoffDifference, CollarConstraint.gaussianMomentumCutoff_eq_zero horder hother.le, zero_smul]

theorem fullCutoffSmoothedMetric_reference_germ (reference difference : TensorField)
    (left right scale : ℝ) (horder : left < right) (point : SpatialPoint) (htime : right < point 0) :
    fullSmoothedMetric reference (fullCutoffDifference difference left right) scale =ᶠ[𝓝 point] reference := by
  filter_upwards [fullCutoffDifference_zero_germ difference left right horder point htime]
    with other hother
  simp only [fullSmoothedMetric, hother, smul_zero, add_zero]


end

end JSPPenrose.CollarCoordinates
