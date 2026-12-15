import JSPPenrose.MixedSlots

/-! The image of simultaneous variations is a real submodule. -/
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

variable (B' : Bulk e d P.forcing) (F' : ScalarPart P u)

lemma joined_add :
    joined (B.add B') (F.add F') σ β J₀ m =
      joined B F σ β J₀ m + joined B' F' σ β J₀ m := by
  funext z
  rcases z with z | z | i
  · change (B.slot z + B'.slot z) + (F.slot z + F'.slot z) =
        (B.slot z + F.slot z) + (B'.slot z + F'.slot z)
    exact add_add_add_comm _ _ _ _
  · change -face (B.add B') (F.add F') σ z = -face B F σ z + -face B' F' σ z
    rw [face_add,Pi.add_apply,neg_add]
  simp only [joined,Separation.join,Sum.elim_inr,Pi.add_apply,delta_add,fee_add,map_add]
  ring

lemma joined_scale (k : ℝ) :
    joined (B.scale k) (F.scale k) σ β J₀ m = k • joined B F σ β J₀ m := by
  funext z
  rcases z with z | z | i
  · change k * B.slot z + k * F.slot z = k * (B.slot z + F.slot z)
    rw [mul_add]
  · change -face (B.scale k) (F.scale k) σ z = k * -face B F σ z
    rw [face_scale,Pi.smul_apply,smul_eq_mul,mul_neg]
  simp only [joined,Separation.join,Sum.elim_inr,Pi.smul_apply,delta_scale,fee_scale,map_smul,smul_eq_mul]
  ring

def space (P : Potential e d) (u : X → ℝ)
    (σ : ConnectedComponents (BoundaryPoint X) → HorizonSign)
    (β : Boost) (J₀ : Operator X →ₗ[ℝ] I → ℝ) (m : ℝ) : Submodule ℝ (Slots d ⊕ BoundaryPoint X ⊕ I → ℝ) where
  carrier := {h | ∃ (B : Bulk e d P.forcing) (F : ScalarPart P u), joined B F σ β J₀ m = h}
  zero_mem' := by
    let B := Bulk.empty e d P.forcing
    let F := ScalarPart.empty P u
    exact ⟨B.scale 0,F.scale 0,(joined_scale B F σ β J₀ m 0).trans (zero_smul _ _)⟩
  add_mem' := by
    rintro _ _ ⟨B,F,rfl⟩ ⟨G,H,rfl⟩
    exact ⟨B.add G,F.add H,joined_add B F σ β J₀ m G H⟩
  smul_mem' := by
    rintro k _ ⟨B,F,rfl⟩
    exact ⟨B.scale k,F.scale k,joined_scale B F σ β J₀ m k⟩

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
