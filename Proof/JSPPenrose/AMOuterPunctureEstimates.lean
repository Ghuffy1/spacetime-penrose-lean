import JSPPenrose.AMOuterPunctureHessian
import JSPPenrose.AMOuterPunctureCost
import JSPPenrose.AMOuterPunctureLevel

/-! A common range of positive levels controls volume source terms and null expansion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open SmoothInitialData RestCorrection Robinson
variable {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

namespace NullEnd
open Cuts
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

open scoped Matrix.Norms.Elementwise RealInnerProductSpace
variable {c : SmoothCoordinateChart X} {f g : X → ℝ} {p : X} {x y z : SpatialPoint}
    {s t r a : ℝ}
local notation "V" => SpatialPoint
local notation "I₃" => (𝓡∂ 3)
local notation "I₁" => 𝓘(ℝ,ℝ)

namespace Puncture

structure Estimates (d : SmoothInitialData X) (g : X → ℝ) (p : X) : Prop where
  lap : 59/10 ≤ d.laplacian g p
  lower : 39/10 * g p ≤ (spd d g p)^2
  upper : (spd d g p)^2 ≤ 41/10 * g p
  covector : d.covectorNorm p (d.secondFundamentalForm p (d.gradient g p)) ≤ 1/10
  regular : 0 < g p → ∂₃ g p ≠ 0
  expand : 0 < g p → spd d g p * (d.levelMeanCurvature g p +
       HorizonSign.future.factor * d.levelTensorTrace g p) ≤ 43/10

variable (B : Seed d c g)
include B

theorem Seed.zero_speed : spd d g (c.chart.symm 0) = 0 := by
  have h := B.speed.self_of_nhds.2
  have h0 : g (c.chart.symm 0) = 0 := by
    simpa using B.radius.self_of_nhds
  rw [h0,mul_zero] at h
  exact sq_eq_zero_iff.mp (h.antisymm (sq_nonneg _))

theorem Seed.estimates :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ p, g p = a → Estimates d g p := by
  apply B.lift
  have hc := (c.chart.continuousAt_symm B.center).eventually (small_cost d B.smooth B.zero_speed)
  filter_upwards [B.speed,B.laplacian_near,B.hessian_near,hc] with x hs hl hh ht
  have hr : 0 < g (c.chart.symm x) → ∂₃ g (c.chart.symm x) ≠ 0 := by
    intro hp h
    have hz : spd d g (c.chart.symm x) = 0 := by
      simp [spd,(d.gradient_eq_zero_iff g _).mpr h,tangentNorm]
    have hl' := hs.1
    rw [hz] at hl'
    linarith
  exact ⟨hl.1,hs.1,hs.2,covector_cost ht,hr,fun hp =>
    expansion ht (hr hp) hl.2 (hh _ (d.unitGradient_unit (hr hp)))⟩

end Puncture

end NullEnd
end JSPPenrose.FixedProfileJet.ExhaustionData
