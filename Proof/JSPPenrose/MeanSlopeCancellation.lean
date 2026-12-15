import JSPPenrose.MeanFirstMoment

/-! Normalize the directional average and isolate the sole small error left by the local equation. -/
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

structure Difference (m : ℝ) (w : E → ℝ) (V : E → E) (f : E → ℝ) (U : E → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  vector : Continuous U
  cancel : NormalFlux U 0
  value : f =ᶠ[cocompact E] w - model m
  field : U =ᶠ[cocompact E] V - force m
  limit : Tendsto (fun z => ‖z‖ * f z) (cocompact E) (𝓝 0)

include S in
lemma difference : ∃ f U, Difference m w V f U := by
  obtain ⟨f,W,hf,he⟩ := residual S
  obtain ⟨Y,hY',hy⟩ := global_extension (n := 0) (f := V)
    ((neighborhoods S.vector).mono fun y h => contDiffAt_zero.mpr
      ⟨{z | ContinuousAt V z},h,fun _ hz => ContinuousAt.continuousWithinAt hz⟩)
  have hY : Continuous Y := hY'.continuous
  exact ⟨f,Y - force m,hf.smooth,hY.sub (force_smooth m).continuous,
    normal_sub (normal_congr S.conserved hy.symm) (force_flux m) hY (force_smooth m).continuous,
    he,hy.sub EventuallyEq.rfl,zero_coefficient hf⟩

variable (D : Difference m w V f U)
include D in
lemma slope_error :
    ∀ᶠ x in cocompact E, ∀ J : E ≃L[ℝ] E, Short J → Matches J (B x) →
      ∀ t, 0 < t → 4*t ≤ ‖x‖ → ∀ v : E,
      t * rate kernel (along f (J v)) J x t =
        -(∫ y, remainder B m f U x (sample J x t y) (J (weight v y))) := by
  filter_upwards [flux_cancel (B := B) D.cancel] with x hx
  intro J hJ hB t ht hr v
  have hs := sample_cont J x t
  have h₁ := weight_integral J v ((D.smooth.continuous_fderiv (by simp)).comp hs)
  have h₂ := weight_integral J v (continuous_const (y := affinePart B m x))
  have h₃ := weight_integral J v ((B x).continuous.comp (D.vector.comp hs))
  simp only [Function.comp_apply] at h₁ h₃
  rw [slope_rate J D.smooth]
  simp only [remainder,sub_apply]
  rw [integral_sub _ h₃,integral_sub h₁ h₂,
    constant_cancel,hx J hJ hB t ht hr v,sub_zero,sub_zero]
  exact h₁.sub h₂

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
