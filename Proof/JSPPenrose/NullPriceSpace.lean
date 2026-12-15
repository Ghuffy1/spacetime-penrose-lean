import JSPPenrose.NullAdmissible
import JSPPenrose.NullEnergy
import JSPPenrose.MixedTrials
import JSPPenrose.MixedSeam
import JSPPenrose.MixedChargeTests

/-! First variations of a supporting linear functional of the ADM energy and momentum. The vector can have unit norm. -/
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

def rate : ℝ :=
  displacement P F.weight F.pole + ⟪-v,(1/2:ℝ) • B.impulse⟫

def record : Slots d ⊕ BoundaryPoint X ⊕ Unit → ℝ :=
  join (B.slot + F.slot) (join 0 (fun _ => 0 - 16*Real.pi*rate B F v))

variable (B' : Bulk e d P.forcing) (F' : ScalarPart P u)

lemma rate_add : rate (B.add B') (F.add F') v = rate B F v + rate B' F' v := by
  simp only [rate,displacement,Bulk.add,ScalarPart.add,smul_add,inner_add_right]
  ring

lemma rate_scale (k : ℝ) : rate (B.scale k) (F.scale k) v = k * rate B F v := by
  simp only [rate,displacement,Bulk.scale,ScalarPart.scale,real_inner_smul_right]
  ring

lemma record_add : record (B.add B') (F.add F') v = record B F v + record B' F' v := by
  funext z
  rcases z with z | z | i
  · exact add_add_add_comm (B.slot z) (B'.slot z) (F.slot z) (F'.slot z)
  · exact (zero_add _).symm
  simp only [record,Separation.join,Sum.elim_inr,Pi.add_apply,rate_add]
  ring

lemma record_scale (k : ℝ) : record (B.scale k) (F.scale k) v = k • record B F v := by
  funext z
  rcases z with z | z | i
  · exact (mul_add k (B.slot z) (F.slot z)).symm
  · exact (mul_zero k).symm
  simp only [record,Separation.join,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,rate_scale]
  ring

def variations (P : Potential e d) (u : X → ℝ) (v : SpatialPoint) :
    Submodule ℝ (Slots d ⊕ BoundaryPoint X ⊕ Unit → ℝ) where
  carrier := {h | ∃ (B : Bulk e d P.forcing) (F : ScalarPart P u), record B F v = h}
  zero_mem' := by
    let B := Bulk.empty e d P.forcing
    let F := ScalarPart.empty P u
    exact ⟨B.scale 0,F.scale 0,(record_scale B F v 0).trans (zero_smul _ _)⟩
  add_mem' := by
    rintro _ _ ⟨B,F,rfl⟩ ⟨G,H,rfl⟩
    exact ⟨B.add G,F.add H,record_add B F v G H⟩
  smul_mem' := by
    rintro k _ ⟨B,F,rfl⟩
    exact ⟨B.scale k,F.scale k,record_scale B F v k⟩

lemma test (hB : Bdd B.slot) (hF : Bdd F.slot) :
    Direction (variations P u v) 0 (B.slot + F.slot) 0 0 (rate B F v) := by
  refine ⟨hB.add hF,constant 0,constant 0, B,F,?_⟩
  simp only [record,neg_zero,zero_mul]

lemma scalar (hF : Bdd F.slot) :
    Direction (variations P u v) 0 F.slot 0 0 (displacement P F.weight F.pole) := by
  simpa only [rate,Bulk.empty,smul_zero,inner_zero_right,zero_add,add_zero] using
    test (Bulk.empty e d P.forcing) F v (constant 0) hF

lemma bulk (hB : Bdd B.slot) (u : X → ℝ) :
    Direction (variations P u v) 0 B.slot 0 0 ⟪-v,(1/2:ℝ) • B.impulse⟫ := by
  simpa only [rate,displacement,ScalarPart.empty,zero_mul,zero_add,add_zero] using
    test B (ScalarPart.empty P u) v hB (constant 0)

end Light
end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
