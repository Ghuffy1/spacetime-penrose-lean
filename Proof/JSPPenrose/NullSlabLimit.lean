import JSPPenrose.NullSlabBound
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! An anisotropic cutoff gives vanishing total divergence under unequal decay rates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace NullEnd.Slab
open Asymptotics Module Bornology RestCorrection
open scoped RealInnerProductSpace
local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "𝓕" => cocompact SpatialPoint
local notation "D" => fderiv ℝ
variable {a b c w x y : E} {f g h : E → ℝ} {s t C : ℝ}
    {B : OrthonormalBasis I ℝ E}

def along (a : E) (f : E → ℝ) (x : E) := D f x a

lemma along_reg (hf : ContDiff ℝ ∞ f) (a : E) : ContDiff ℝ ∞ (along a f) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

lemma integral_test (hi : Integrable f) (w : E) :
    Tendsto (fun t => ∫ x, test w t x * f x) atTop (𝓝 (∫ x, f x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (.of_forall fun t => (test_reg w t).continuous.aestronglyMeasurable.mul hi.1) _ hi.norm
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [test_flat w x] with t ht
    rw [Pi.mul_apply,ht.1,one_mul]
  filter_upwards with t
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (test_le w t x)

lemma test_along (hf : ContDiff ℝ ∞ f) (a w : E) (ht : 1 ≤ t) :
    Integrable (fun x => test w t x * along a f x) :=
  ((test_reg w t).continuous.mul (along_reg hf a).continuous).integrable_of_hasCompactSupport
    (test_compact w ht).mul_right

lemma cancel (hf : ContDiff ℝ ∞ f) (hd : Drops s f) (hs : 0 ≤ s)
    (ha : Scale B a t) (h : 2 < s+t) :
    Tendsto (fun r => ∫ x, test (B 0) r x * along a f x) atTop (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := ha.bound
  have hu : Tendsto (fun r => ∫ x, along a (test (B 0) r) x * f x) atTop
      (𝓝 (∫ _ : E, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun r => ((along_reg (test_reg _ _) a).continuous.mul
        hf.continuous).aestronglyMeasurable) _ ((majorant hf.continuous hd hs h B).const_mul K)
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [test_flat (B 0) x] with r hr
      rw [Pi.mul_apply,along,hr.2,ContinuousLinearMap.zero_apply,zero_mul]
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    filter_upwards with x
    rw [Pi.mul_apply,norm_mul,mul_comm ‖f x‖,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb r hr x) (norm_nonneg _)
  rw [integral_zero] at hu
  apply (show Tendsto (fun r => -(∫ x, along a (test (B 0) r) x * f x)) atTop (𝓝 0)
    by simpa using hu.neg).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  have ht := test_reg (B 0) r
  have hc := test_compact (B 0) hr
  exact (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((along_reg ht a).continuous.mul hf.continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ a).mul_right) (test_along hf a (B 0) hr)
    ((ht.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => ht.differentiable (by simp) x) (fun x _ => hf.differentiable (by simp) x)).symm

end NullEnd.Slab

end JSPPenrose.FixedProfileJet.ExhaustionData
