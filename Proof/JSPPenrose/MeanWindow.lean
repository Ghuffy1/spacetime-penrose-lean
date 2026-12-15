import JSPPenrose.MeanCore

/-! Compact translated and rescaled tests for scalar and directional means. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Mean
open Twist SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 105000

local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
local notation "G" => Develop.Form SpatialPoint

variable {x y z v : E} {t r : ℝ}

variable {w k : E → ℝ} (J : E ≃L[ℝ] E)

local notation "I₀" => ContinuousLinearEquiv.refl ℝ E
variable {φ : E → ℝ}

def center (J : E ≃L[ℝ] E) (x : E) (t : ℝ) (z : E) := J.symm (t⁻¹ • (z - x))
def window (φ : E → ℝ) (J : E ≃L[ℝ] E) (x : E) (t : ℝ) (z : E) :=
  t * φ (center J x t z)

lemma center_sample (ht : 0 < t) (x y : E) :
    center J x t (sample J x t y) = y := by
  rw [center,sample,add_sub_cancel_left,inv_smul_smul₀ ht.ne',J.symm_apply_apply]

lemma sample_center (ht : 0 < t) (x z : E) :
    sample J x t (center J x t z) = z := by
  rw [sample,center,J.apply_symm_apply,smul_inv_smul₀ ht.ne',add_sub_cancel]

lemma window_smooth (h : ContDiff ℝ ∞ φ) (x : E) (t : ℝ) :
    ContDiff ℝ ∞ (window φ J x t) := by
  unfold window center
  fun_prop

lemma window_compact (h : HasCompactSupport φ) (ht : 0 < t) (x : E) :
    HasCompactSupport (window φ J x t) := by
  have hk := h.image (sample_cont J x t)
  apply hk.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hk.isClosed
  intro z hz
  refine ⟨center J x t z,?_,sample_center J ht x z⟩
  by_contra h'
  exact hz (by rw [window,image_eq_zero_of_notMem_tsupport h',mul_zero])

lemma window_diff (h : ContDiff ℝ ∞ φ) (ht : 0 < t) (x z a : E) :
    fderiv ℝ (window φ J x t) z a =
      fderiv ℝ φ (center J x t z) (J.symm a) := by
  have hc : HasFDerivAt (center J x t)
      (J.symm.toContinuousLinearMap.comp (t⁻¹ • ContinuousLinearMap.id ℝ E)) z :=
    J.symm.hasFDerivAt.comp z (((hasFDerivAt_id z).sub_const x).const_smul t⁻¹)
  have hh := (((h.differentiable (by simp) _).hasFDerivAt.comp z hc).const_mul t)
  change HasFDerivAt (window φ J x t) _ z at hh
  rw [hh.fderiv,smul_apply,smul_eq_mul,comp_apply,comp_apply,smul_apply,id_apply,map_smul,
    map_smul,smul_eq_mul,mul_inv_cancel_left₀ ht.ne']
  rfl

lemma window_at (h : ContDiff ℝ ∞ φ) (ht : 0 < t) (x y a : E) :
    fderiv ℝ (window φ J x t) (sample J x t y) a = fderiv ℝ φ y (J.symm a) := by
  rw [window_diff J h ht,center_sample J ht]

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
