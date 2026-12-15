import JSPPenrose.MixedDirection
import JSPPenrose.PotentialFeasible

/-! The strict conformal direction belongs to the variation submodule. -/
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

def correcting (P : Potential e d) (u : X → ℝ) (hb : Bdd P.φ) : ScalarPart P u where
  value := P.φ
  weight := 1
  pole := 0
  slot := P.response
  smooth := P.reg
  bounded := hb
  relates := forced P
  limit := (mul_one _).symm
  model := Eventually.of_forall fun _ => by simp [FarField.blend]

variable [ConnectedSpace X]
lemma strict (P : Potential e d) (u : X → ℝ)
    (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty) (h : RegularArea J₀) :
    P.StrictIn (space P u σ β J₀ m) := by
  have hf := (only_scalar (correcting P u (P.bounded_field hd hc)) σ β J₀ m h
    (P.bounded hd hc)).test
  have he : -((4:ℝ) • Face.slopeAt d P.φ) = fun _ => 4 := by
    funext z
    rw [Pi.neg_apply,Pi.smul_apply,smul_eq_mul,show Face.slopeAt d P.φ z = -1 from P.normal z]
    norm_num
  change join P.response (join (-((4:ℝ) • Face.slopeAt d P.φ)) _) ∈ _ at hf
  rw [he] at hf
  exact ⟨_,continuous_bdd (continuous_const.mul
    (h _ (Conformal.good d P.reg).metric_reg) |>.sub continuous_const),hf⟩

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
