import JSPPenrose.MeanIntegration

/-! The vector weight arising from differentiating a mean is the gradient of a compact test. -/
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

def test (v y : E) := fderiv ℝ primitive y v
def weight (v y : E) := partialK v y • y + kernel y • v

lemma test_reg (v : E) : ContDiff ℝ ∞ (test v) :=
  (primitive_smooth.fderiv_right (by simp)).clm_apply contDiff_const

lemma test_value (v y : E) : test v y = kernel y * ⟪y,v⟫ := by
  rw [test,primitive_diff,smul_apply,smul_eq_mul]
  rfl

lemma test_zero (v : E) (hy : 1 ≤ ‖y‖) : test v y = 0 := by
  rw [test_value,kernel_zero hy,zero_mul]

lemma test_compact (v : E) : HasCompactSupport (test v) := supported (test_zero v)

lemma test_swap (v a y : E) :
    fderiv ℝ (test v) y a = fderiv ℝ (test a) y v := by
  have hh := (primitive_smooth.fderiv_right (by simp) (m := ∞)).differentiable (by simp) y
  have he (u b : E) : fderiv ℝ (test u) y b =
      fderiv ℝ (fderiv ℝ primitive) y b u := by
    let L := ContinuousLinearMap.apply ℝ ℝ u
    change fderiv ℝ (L ∘ fderiv ℝ primitive) y b = _
    rw [fderiv_comp y L.differentiableAt hh,L.fderiv]
    rfl
  rw [he,he]
  exact primitive_smooth.contDiffAt.isSymmSndFDerivAt (by simp) _ _

lemma test_diff (v y a : E) : fderiv ℝ (test v) y a = ⟪weight v y,a⟫ := by
  rw [test_swap]
  have he : test a = fun z => kernel z * innerSL ℝ a z := by
    funext z
    rw [test_value,real_inner_comm a z]
    rfl
  rw [he,fderiv_fun_mul (kernel_smooth.differentiable (by simp) _) (innerSL ℝ a).differentiableAt,
    (innerSL ℝ a).fderiv,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,weight,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,partialK]
  simp only [innerSL_apply_apply,real_inner_comm a y,real_inner_comm a v]
  ring

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
