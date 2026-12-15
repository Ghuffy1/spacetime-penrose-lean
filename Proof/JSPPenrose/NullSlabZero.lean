import JSPPenrose.NullSlabLimit

/-! Integrating a divergence with two transverse components and a faster decaying longitudinal component. -/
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

variable {ρ σ : ℝ} {j : E → ℝ}

theorem integral_zero (B : OrthonormalBasis I ℝ E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hr : 1/2 < ρ) (hs : 1/2 < σ)
    (h₀ : Drops (3/2 + ρ) f) (h₁ : Drops (1 + σ) g) (h₂ : Drops (1 + σ) h)
    (hi : Integrable j)
    (he : ∀ x, j x = along (B 0) f x + along (B 1) g x + along (B 2) h x) :
    (∫ x, j x) = 0 := by
  have hF := cancel hf h₀ (by linarith) (normal B) (by linarith)
  have hG := cancel hg h₁ (by linarith) (horizontal B (i:=1) (by decide)) (by linarith)
  have hH := cancel hh h₂ (by linarith) (horizontal B (i:=2) (by decide)) (by linarith)
  have ht := (hF.add hG).add hH
  rw [add_zero,add_zero] at ht
  apply tendsto_nhds_unique (integral_test hi (B 0))
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t h
  have ha := test_along hf (B 0) (B 0) h
  have hb := test_along hg (B 1) (B 0) h
  have hc := test_along hh (B 2) (B 0) h
  rw [← integral_add ha hb]
  refine (integral_add (ha.add hb) hc).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.add_apply,he,mul_add]

end NullEnd.Slab

end JSPPenrose.FixedProfileJet.ExhaustionData
