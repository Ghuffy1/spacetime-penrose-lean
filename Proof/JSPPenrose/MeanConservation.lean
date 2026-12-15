import JSPPenrose.MeanIntegralTransport
import JSPPenrose.MeanWindow

/-! Vanishing of a local flux pairing when a translated test misses the core. -/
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

variable {U : E → E} {m : ℝ}

def Short (J : E ≃L[ℝ] E) := ∀ y, ‖J y‖ ≤ 2 * ‖y‖

lemma id_short : Short I₀ := by
  intro y
  change ‖y‖ ≤ 2 * ‖y‖
  linarith [norm_nonneg y]

lemma displacement (hj : Short J) (ht : 0 < t) (x : E) (hy : ‖y‖ ≤ 1) :
    ‖sample J x t y - x‖ ≤ 2 * t := by
  rw [sample,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le]
  nlinarith [hj y]

lemma distant (hj : Short J) (ht : 0 < t) (hr : 4*t ≤ ‖x‖) (hy : ‖y‖ ≤ 1) :
    ‖x‖/2 ≤ ‖sample J x t y‖ := by
  have hh := norm_sub_norm_le x (sample J x t y)
  rw [norm_sub_rev] at hh
  linarith [displacement J hj ht x hy]

lemma misses (hj : Short J) (hz : ∀ z, 1 ≤ ‖z‖ → φ z = 0)
    (ht : 0 < t) (hr : 4*t ≤ ‖x‖) (hy : ‖y‖ < ‖x‖/2) : window φ J x t y = 0 := by
  have he : 1 ≤ ‖center J x t y‖ := by
    by_contra! hn
    have hh := distant J hj ht hr hn.le
    rw [sample_center J ht] at hh
    exact hy.not_ge hh
  rw [window,hz _ he,mul_zero]

lemma local_test (hU : NormalFlux U m) (hφ : ContDiff ℝ ∞ φ)
    (hz : ∀ z, 1 ≤ ‖z‖ → φ z = 0) :
    ∀ᶠ x in cocompact E, ∀ J : E ≃L[ℝ] E, Short J → ∀ t, 0 < t → 4*t ≤ ‖x‖ →
      (∫ y, fderiv ℝ φ y (J.symm (U (sample J x t y)))) = 0 := by
  obtain ⟨R,_,hR⟩ := hU
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (2*R)] with x hx
  intro L hL t ht hr
  have hc : HasCompactSupport φ := supported (fun {z} => hz z)
  have hg : FlatTest (window φ L x t) R 0 :=
    ⟨window_smooth L hφ x t,window_compact L hc ht x,fun y hy =>
      misses L hL hz ht hr (by linarith)⟩
  have he := hR _ _ hg
  rw [mul_zero] at he
  have hs := sample_zero L x ht (fun z => fderiv ℝ (window φ L x t) z (U z)) he
  simp_rw [window_at L hφ ht] at hs
  exact hs

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
