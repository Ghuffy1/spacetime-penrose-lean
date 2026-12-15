import JSPPenrose.CutSectionOld

/-! Local geometry needed for the small conformal excision. The level function has quadratic behavior at its zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open SmoothInitialData RestCorrection Robinson
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

namespace NullEnd
open Cuts
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

abbrev spd (d : SmoothInitialData X) (g : X → ℝ) (x : X) := d.tangentNorm x (d.gradient g x)

structure BallProfile (d : SmoothInitialData X) where
  g : X → ℝ
  regular : C∞ g
  unit : ∀ x, g x ∈ Icc (0:ℝ) 1
  support : HasCompactSupport (fun x => 1 - g x)
  source : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ x, g x = a →
    59/10 ≤ d.laplacian g x ∧
    39/10 * a ≤ (spd d g x)^2 ∧ (spd d g x)^2 ≤ 41/10 * a ∧
    d.covectorNorm x (d.secondFundamentalForm x (d.gradient g x)) ≤ 1/10
  sections : ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ P : Section X,
    P.f = (fun x => g x - a) ∧ ConnectedSpace P.Outside ∧
    ((𝓡∂ 3).boundary P.Outside).Nonempty ∧
    ∀ x, g x = a →
      spd d g x * (d.levelMeanCurvature P.f x +
        HorizonSign.future.factor * d.levelTensorTrace P.f x) ≤ 43/10

end NullEnd

end JSPPenrose.FixedProfileJet.ExhaustionData
