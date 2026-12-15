import JSPPenrose.NullBallSpec
import JSPPenrose.AMOuterChartNormalize
import JSPPenrose.QuadraticCoordinateGeometry

/-! Normalize the tangent metric and center the coordinates at the excision point. -/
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

theorem centered (d : SmoothInitialData X) (hp : (I₃).IsInteriorPoint p) :
    ∃ c : SmoothCoordinateChart X, 0 ∈ c.chart.target ∧ c.chart.symm 0 = p ∧
      c.metricInCoordinates d 0 = 1 := by
  obtain ⟨b,z,hz,he,hm⟩ := JSPPenrose.AMOuter.Chart.chart_at_point d hp
  let L := (Homeomorph.addRight z).toOpenPartialHomeomorph
  have h₁ : ContDiffOn ℝ ∞ L L.source := (contDiff_id.add contDiff_const).contDiffOn
  have h₂ : ContDiffOn ℝ ∞ L.symm L.target := (contDiff_id.sub contDiff_const).contDiffOn
  let c := b.changeCoordinates L h₁ h₂
  have hl : L 0 = z := zero_add z
  have hc : 0 ∈ c.chart.target := ⟨mem_univ _,show L 0 ∈ b.chart.target by rwa [hl]⟩
  refine ⟨c,hc,(congrArg b.chart.symm hl).trans he,?_⟩
  have hd : fderiv ℝ L 0 = ContinuousLinearMap.id ℝ V := ((hasFDerivAt_id (0:V)).add_const z).fderiv
  rw [← hm]
  ext i j
  unfold c SmoothCoordinateChart.metricInCoordinates
  rw [b.changeCoordinates_inverseDifferential L h₁ h₂ hc,hd]
  change d.metric.inner (b.chart.symm (L 0))
    (b.inverseDifferential (L 0) (spatialDirection i))
    (b.inverseDifferential (L 0) (spatialDirection j)) = _
  rw [hl]

structure Seed (d : SmoothInitialData X) (c : SmoothCoordinateChart X) (g : X → ℝ) : Prop where
  center : 0 ∈ c.chart.target
  normal : c.metricInCoordinates d 0 = 1
  smooth : C∞ g
  unit : ∀ x, g x ∈ Icc (0:ℝ) 1
  support : HasCompactSupport (fun x => 1-g x)
  radius : ∀ᶠ x in 𝓝 (0:V), g (c.chart.symm x) = ‖x‖^2
  unique : ∀ p, g p = 0 → p = c.chart.symm 0

end Puncture

end NullEnd
end JSPPenrose.FixedProfileJet.ExhaustionData
