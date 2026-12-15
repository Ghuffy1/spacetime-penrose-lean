import JSPPenrose.NullNormalize
import JSPPenrose.NullPositive
import JSPPenrose.MomentRegularity
import JSPPenrose.StationaryLapse
import JSPPenrose.VariationCompactDirections

/-! Equality in a supporting direction produces a stationary lapse and shift on the boundaryless data. -/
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

namespace Light
variable (v : SpatialPoint)
open SchwarzschildGraph

variable [ConnectedSpace X] {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

theorem stationary (hc : d.IsComplete) (hd : e.HasRequiredDecay d) (hi : d.HasIntegrableConstraints)
    (hk : e.compactSet.Nonempty) (hdec : d.SatisfiesDominantEnergyCondition)
    (he : (𝓡∂ 3).boundary X = ∅) (hv : ‖v‖ ≤ 1) (hz : q.energy + ⟪-v,q.momentum⟫ = 0) :
    ∃ R : Potentials d, Twist.Equations R ∧ (∀ x, 0 < R.u x) ∧
      Twist.Falloff (R.u ∘ e.chart.symm) 1 ∧
      Twist.Falloff (𝐶.vectorInCoordinates R.Y) (-v) := by
  let : IsEmpty (BoundaryPoint X) :=
    ⟨fun x => (show x.val ∈ (∅ : Set X) from he.subset x.property).elim⟩
  obtain ⟨P⟩ := Feasible.potential hd hk
  obtain ⟨u,hu⟩ := existsCoulomb hd
  obtain ⟨N⟩ := multiplier (Light.strong v P u hd hk)
    (Light.forbidden v P hu hc hd hi hk hdec hv hz (NullEnd.positive he hk))
  have L := Light.tests N hd hdec
  obtain ⟨R,hR⟩ := L.regularity P.forcing_smooth P.forcing_pos
  have A := hR.adjoint e hdec L
  obtain ⟨hl,hy⟩ := light_normalize N ⟨hd,hk⟩ A hR hu
  refine ⟨R,A.equations,?_,hl,hy⟩
  obtain ⟨y,h⟩ := (hl.limit.eventually_const_lt zero_lt_one).exists
  intro x
  apply A.equations.positive A.nonnegative ⟨_,h.ne'⟩ x
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    (fun hx => (show x ∈ (∅ : Set X) from he.subset hx).elim)

end Light
end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
