import JSPPenrose.BrayNullLimit
import JSPPenrose.BrayNullMaximum

/-! Rigidity of a null stationary end on a manifold without boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

theorem null_electric [T2Space X] [ConnectedSpace X] {e : AsymptoticEnd X} {w : SpatialPoint}
    (A : End e d) (H : Equations R) (hV : ∀ x, Vanishes R x)
    (hN : ∀ x, R.N x = 0) (hu : ∀ x, 0 < R.u x)
    (hf : Falloff (R.u ∘ e.chart.symm) 1)
    (hw : Falloff (e.toSmoothCoordinateChart.vectorInCoordinates R.Y) w)
    (hi : ∀ x : X, (𝓡∂ 3).IsInteriorPoint x) : ∀ x, electric R x = 0 :=
  NullKilling.of_limit ⟨H,hV,hN,hu⟩ hi (NullKilling.decay (NullKilling.data hN A hf hw))

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

