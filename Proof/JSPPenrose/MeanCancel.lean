import JSPPenrose.MeanCoulomb
import JSPPenrose.MeanExtension

/-! The residual vector density has zero flux on every compact test that is constant near the core. -/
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

lemma integrable_test {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hv : Continuous V) : Integrable (fun z => fderiv ℝ g z (V z)) := by
  apply ((hg.continuous_fderiv (by simp)).clm_apply hv).integrable_of_hasCompactSupport
  apply (hc.fderiv ℝ).mono'
  intro z hz
  by_contra h
  exact hz (by dsimp only; rw [image_eq_zero_of_notMem_tsupport h,zero_apply])

lemma test_mono {g : E → ℝ} {c s : ℝ} (h : FlatTest g r c) (hs : s ≤ r) : FlatTest g s c :=
  ⟨h.smooth,h.compact,fun y hy => h.flat y (hy.trans_le hs)⟩

lemma normal_congr (h : NormalFlux V m) (he : V =ᶠ[cocompact E] U) : NormalFlux U m := by
  obtain ⟨a,ha,hh⟩ := h
  obtain ⟨b,_,hb⟩ := beyond he
  refine ⟨max a b,ha.trans_le (le_max_left _ _),?_⟩
  intro g c hg
  rw [← hh g c (test_mono hg (le_max_left _ _))]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : ‖z‖ < max a b
  · rw [hg.flat_zero hz,zero_apply,zero_apply]
  rw [show V z = U z from hb _ ((le_max_right _ _).trans (le_of_not_gt hz))]

lemma normal_sub (h : NormalFlux V m) (h' : NormalFlux U m)
    (hv : Continuous V) (hu : Continuous U) : NormalFlux (V-U) 0 := by
  obtain ⟨a,ha,h₁⟩ := h
  obtain ⟨b,_,h₂⟩ := h'
  refine ⟨max a b,ha.trans_le (le_max_left _ _),?_⟩
  intro g c hg
  simp only [Pi.sub_apply,map_sub]
  rw [integral_sub (integrable_test hg.smooth hg.compact hv)
    (integrable_test hg.smooth hg.compact hu),
    h₁ g c (test_mono hg (le_max_left _ _)),h₂ g c (test_mono hg (le_max_right _ _))]
  ring

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
