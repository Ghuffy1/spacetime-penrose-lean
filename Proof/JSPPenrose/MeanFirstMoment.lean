import JSPPenrose.MeanFrozenError
import JSPPenrose.MeanFrameBound
import JSPPenrose.MeanKernelNorm

/-! The first moment cancels constant covectors and frozen conserved fluxes uniformly in every direction. -/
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

variable {m : ℝ} {w f : E → ℝ} {V U : E → E} {B : E → G}
  (S : ScalarEnd w V B m)

lemma weight_zero (v : E) (hy : 1 < ‖y‖) : weight v y = 0 := by
  rw [weight,partialK_out v hy,kernel_zero hy.le,zero_smul,zero_smul,add_zero]

lemma weight_cont (v : E) : Continuous (weight v) :=
  ((partialK_smooth v).continuous.smul continuous_id).add
    (kernel_smooth.continuous.smul (continuous_const (y := v)))

lemma weight_integral (J : E ≃L[ℝ] E) (v : E) {Q : E → Λ} (h : Continuous Q) :
    Integrable (fun y => Q y (J (weight v y))) := by
  apply (h.clm_apply (J.continuous.comp (weight_cont v))).integrable_of_hasCompactSupport
  apply (isCompact_closedBall (0:E) 1).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  rw [mem_closedBall,dist_zero_right]
  by_contra! h'
  exact hy (by simp only [Function.comp_apply,weight_zero v h',map_zero])

lemma constant_cancel (J : E ≃L[ℝ] E) (v : E) (l : Λ) :
    (∫ y, l (J (weight v y))) = 0 := by
  have h := slope_rate J l.contDiff 0 v 0
  simp only [zero_mul,ContinuousLinearMap.fderiv,zero_eq_neg] at h
  exact h

lemma flux_cancel (hU : NormalFlux U 0) :
    ∀ᶠ x in cocompact E, ∀ J : E ≃L[ℝ] E, Short J → Matches J (B x) →
      ∀ t, 0 < t → 4*t ≤ ‖x‖ → ∀ v : E,
      (∫ y, B x (U (sample J x t y)) (J (weight v y))) = 0 := by
  obtain ⟨R,_,hR⟩ := hU
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (2*R)] with x hx
  intro J hJ hB t ht hr v
  have hg : FlatTest (window (test v) J x t) R 0 :=
    ⟨window_smooth J (test_reg v) x t,window_compact J (test_compact v) ht x,fun y hy =>
      misses J hJ (fun z h => test_zero v h) ht hr (by linarith)⟩
  have he := hR _ _ hg
  rw [mul_zero] at he
  have hs := sample_zero J x ht (fun z => fderiv ℝ (window (test v) J x t) z (U z)) he
  simp_rw [window_at J (test_reg v) ht,test_diff] at hs
  simp_rw [hB.pair]
  exact hs

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
