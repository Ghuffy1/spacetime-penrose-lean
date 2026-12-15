import JSPPenrose.MixedCharge

/-! The same variation space contains both exact ADM tests at the selected cut. -/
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

variable [TopologicalSpace I] [CompactSpace I] [CompactSpace (BoundaryPoint X)] {t : I}

variable [ConnectedSpace X] {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

def ZeroOnSeam (t : I) (J₀ : Operator X →ₗ[ℝ] I → ℝ) :=
  ∀ A : Operator X, (∀ z : BoundaryPoint X, A z.val = 0) → J₀ A t = 0

theorem charge (P : Potential e d) (q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d))
    (hu : Scalar e u coulomb) (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty)
    (h : RegularArea J₀) (hz : ZeroOnSeam t J₀) :
    ChargeDirections (space P u σ β J₀ q.mass) t q β P.forcing := by
  constructor
  · intro f hf r hr
    obtain ⟨Z,hZ⟩ := Dyads.build hd (0:E)
    obtain ⟨_,_,hs,hb⟩ := charge_samples hZ hf hd hc P.toWeight
    refine ⟨⟨_,h _ (good d hf.smooth).metric_reg,hz _ (electric_zero hf),?_⟩,hs⟩
    rw [price_scalar hd hf hr]
    simpa only [electricPart,zero_mul,one_mul,zero_add,electric_face d hf,smul_zero] using
      only_scalar (electricPart P hu hf hd hc) σ β J₀ q.mass h (hb.smul 8)
  intro Z p hZ r hr
  obtain ⟨hs,hb,_⟩ := charge_samples hZ hu hd hc P.toWeight
  refine ⟨⟨0,continuous_const,rfl,?_⟩,hs⟩
  rw [price_momentum hZ hr]
  have hn : Face.signed σ 0 = 0 := by funext y; simp [Face.signed]
  simpa only [spatialPart,hn,map_zero] using
    only_bulk (P:=P) (spatialPart d P.forcing hZ) σ β J₀ q.mass h (hb.smul 2) u

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
