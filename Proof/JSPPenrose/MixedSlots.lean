import JSPPenrose.MixedBulk
import JSPPenrose.MixedScalar

/-! The first variations of the metric, signed expansion and ADM support energy. -/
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

def delta : Operator X := B.metric + Conformal.metric F.value

def face : BoundaryPoint X → ℝ := Face.signed σ B.height + (4:ℝ) • Face.slopeAt d F.value

def fee := FarField.price P β F.weight F.pole B.impulse

def joined : Slots d ⊕ BoundaryPoint X ⊕ I → ℝ :=
  join (B.slot + F.slot) (join (-face B F σ)
    (fun i => 2 * kappa m * J₀ (delta B F) i - 16 * Real.pi * fee B F β))

lemma delta_reg : SmoothOp (delta B F) :=
  add_reg B.good.metric_reg (Conformal.good d F.smooth).metric_reg

lemma face_cont : Continuous (face B F σ) := (Face.signed_cont σ B.smooth).add
  (continuous_const.mul (slope_regular d.boundaryUnitNormal F.smooth).continuous)

variable (B' : Bulk e d P.forcing) (F' : ScalarPart P u)

lemma delta_add : delta (B.add B') (F.add F') = delta B F + delta B' F' := by
  change B.metric + B'.metric + Conformal.metric (F.value + F'.value) = _
  rw [metric_add,delta,delta]
  abel

lemma delta_scale (k : ℝ) : delta (B.scale k) (F.scale k) = k • delta B F := by
  change k • B.metric + Conformal.metric (k • F.value) = _
  rw [metric_smul,delta,smul_add]

lemma face_add : face (B.add B') (F.add F') σ = face B F σ + face B' F' σ := by
  funext z
  simp only [face,Face.signed,Face.slopeAt,slope,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Bulk.add,ScalarPart.add,diff_add F.smooth F'.smooth]
  ring

lemma face_scale (k : ℝ) : face (B.scale k) (F.scale k) σ = k • face B F σ := by
  funext z
  simp only [face,Face.signed,Face.slopeAt,slope,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Bulk.scale,ScalarPart.scale,diff_scale k F.smooth]
  ring

lemma fee_add : fee (B.add B') (F.add F') β = fee B F β + fee B' F' β := by
  simp only [fee,FarField.price,Bulk.add,ScalarPart.add,smul_add,inner_add_right]
  ring

lemma fee_scale (k : ℝ) : fee (B.scale k) (F.scale k) β = k * fee B F β := by
  simp only [fee,FarField.price,Bulk.scale,ScalarPart.scale,real_inner_smul_right]
  ring

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
