import JSPPenrose.FacesLocal

/-! The signed response of both null expansions to a pure tensor shift. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Velocity
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000

open Feasible Parallel ContinuousLinearMap
variable {n : ℕ} {F G : ℝ → X → ℝ} {a b c : X → ℝ}
local notation "SD" => ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

local notation "J" => SpatialIndex
local notation "𝑔" => d.metric.inner
variable {o : X} {P : Local.Window o} {D : ℝ → SmoothInitialData X} {A : Operator X}
  {Y Z : ℝ → SpatialVectorField X} {U : SpatialVectorField X}

namespace Face

open RestCorrection
variable {d' : SmoothInitialData X} {z : BoundaryPoint X}
  {r : ℝ} {s : HorizonSign}

omit [T2Space X]

lemma affine (d : SmoothInitialData X) (z : BoundaryPoint X) (s : HorizonSign) (r : ℝ) :
    (d.affineSecondFundamental 1 r).boundaryUnitNormal.nullExpansion s z =
      d.boundaryUnitNormal.nullExpansion s z + s.factor * (2*r) := by
  let n := d.boundaryUnitNormal.extension z
  have hs : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun y => TotalSpace.mk' SpatialPoint y (n y)) z.val :=
    (d.boundaryUnitNormal.extension_smooth z).mdifferentiableAt (by simp)
  have ha : ∀ᶠ y in 𝓝 z, n y.val = d.boundaryUnitNormal.value y :=
    d.boundaryUnitNormal.extension_agrees z
  have hb : ∀ᶠ y in 𝓝 z, n y.val =
      (d.affineSecondFundamental 1 r).boundaryUnitNormal.value y := ha
  have hu : d.metric.inner z.val (n z.val) (n z.val) = 1 := by
    rw [ha.self_of_nhds]
    exact (d.boundaryUnitNormal.isUnitNormal z).1
  rw [(d.affineSecondFundamental 1 r).boundaryUnitNormal.nullExpansion_eq_of_extension s z n hs hb,
    d.boundaryUnitNormal.nullExpansion_eq_of_extension s z n hs ha,
    EmbeddedSurface.nullExpansion_eq,EmbeddedSurface.nullExpansion_eq,
    EmbeddedSurface.meanCurvature_eq,EmbeddedSurface.meanCurvature_eq]
  change LinearMap.trace ℝ (SpatialTangent z.val) (d.connection n z.val).toLinearMap -
      d.metric.inner z.val (n z.val) (d.connection n z.val (n z.val)) +
      s.factor * ((d.affineSecondFundamental 1 r).intrinsicTrace
        (d.affineSecondFundamental 1 r).secondFundamentalForm z.val -
        (d.affineSecondFundamental 1 r).secondFundamentalForm z.val (n z.val) (n z.val)) =
    LinearMap.trace ℝ (SpatialTangent z.val) (d.connection n z.val).toLinearMap -
      d.metric.inner z.val (n z.val) (d.connection n z.val (n z.val)) +
      s.factor * (d.intrinsicTrace d.secondFundamentalForm z.val -
      d.secondFundamentalForm z.val (n z.val) (n z.val)) + s.factor * (2*r)
  rw [d.affineSecondFundamental_trace,d.affineSecondFundamental_apply,hu]
  ring

end Face

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
