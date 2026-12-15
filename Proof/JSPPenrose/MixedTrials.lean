import JSPPenrose.MixedPath
import JSPPenrose.MixedSpace
import JSPPenrose.FeasiblePaths

/-! Every member of the submodule is realized by a single path, given the area envelope. -/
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

variable {e : AsymptoticEnd X}
open Normalization RestCorrection
open scoped RealInnerProductSpace
namespace Velocity.Mixed
open Directions Feasible Parallel FarField Bornology
local notation "E" => SpatialPoint
local notation "𝓕" => cocompact SpatialPoint
local notation "χ" => e.chart.symm
local notation "𝐶" => e.toSmoothCoordinateChart
variable {A L A' L' : Operator X} {V₁ V₂ : SpatialVectorField X}
    {p p' : E} {Z : Dyads X} {k : ℝ}

open Directions.Conformal
variable {u : X → ℝ} {P : Potential e d} {a b a' b' : ℝ}
    {φ ψ φ' ψ' : Slots d → ℝ}

variable (B : Bulk e d P.forcing) (F : ScalarPart P u)
open Asymptotics AsymptoticEnd

open SchwarzschildGraph
variable {I : Type*} (σ : ConnectedComponents (BoundaryPoint X) → HorizonSign)
  (β : Boost) (J₀ : Operator X →ₗ[ℝ] I → ℝ) (m : ℝ)

variable {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}
    [ConnectedSpace X]

def AreaEnvelope (P : Potential e d) (u : X → ℝ) (J₀ : Operator X →ₗ[ℝ] I → ℝ) :=
  ∀ (B : Bulk e d P.forcing) (F : ScalarPart P u),
    Envelope (fun s => (path B F s).minimumSmoothEnclosingArea) (J₀ (delta B F))

theorem trials (hc : d.IsComplete) (hd : e.HasRequiredDecay d) (hi : d.HasIntegrableConstraints)
    (hb : e.compactSet.Nonempty) (hq : ‖q.momentum‖ < q.energy)
    (he : d.SatisfiesDominantEnergyCondition)
    (hz : ∀ p : BoundaryPoint X,
      d.boundaryUnitNormal.nullExpansion (σ (ConnectedComponents.mk p)) p = 0)
    (hu : Scalar e u coulomb) (hen : AreaEnvelope P u J₀) :
    Paths q β P.forcing id σ (space P u σ β J₀ q.mass) := by
  rintro _ ⟨B,F,rfl⟩
  obtain ⟨Z,hZ⟩ := Dyads.build hd B.impulse
  have hm := follows B F hd hb hu hZ
  refine ⟨path B F,B.slot + F.slot,-face B F σ,J₀ (delta B F),fee B F β,
    ⟨?_,?_,?_,hen B F,FarField.admissible hZ P hu hc hd hi hb hq β hm⟩,rfl⟩
  · exact Conformal.combined F.smooth F.bounded B.good (Polynomial.tensor_jet B.good.toFields)
      B.relates F.relates P.forcing_pos he
  · exact FarField.tail hZ P hu hd hb he hm (by rw [Pi.add_apply,B.limit,F.limit,zero_add])
  rw [face,neg_add,← sub_eq_add_neg]
  exact Face.combined B.good.toFields hz B.fixed B.face B.smooth F.smooth F.bounded

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
