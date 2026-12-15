import JSPPenrose.MixedSpace

/-! Admissible bounded directions in the image of the linear variation map. -/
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

def RegularArea (J₀ : Operator X →ₗ[ℝ] I → ℝ) : Prop :=
  ∀ A, SmoothOp A → Continuous (J₀ A)

lemma variation (h : RegularArea J₀) (hB : Bdd B.slot) (hF : Bdd F.slot) :
    Direction (space P u σ β J₀ m) (2 * kappa m) (B.slot + F.slot)
      (face B F σ) (J₀ (delta B F)) (fee B F β) :=
  ⟨hB.add hF,continuous_bdd (face_cont B F σ),continuous_bdd (h _ (delta_reg B F)),B,F,rfl⟩

omit [T2Space X] in
lemma empty_metric : Conformal.metric (0 : X → ℝ) = 0 := by
  funext y
  simp [Conformal.metric,isotropic]

lemma slope_empty (d : SmoothInitialData X) : Face.slopeAt d 0 = 0 := by
  funext y
  change δ (fun _ : X => (0:ℝ)) y.val (d.boundaryUnitNormal.value y) = 0
  rw [mvfderiv_const]
  rfl

lemma only_bulk (h : RegularArea J₀) (hB : Bdd B.slot) (u : X → ℝ) :
    Direction (space P u σ β J₀ m) (2 * kappa m) B.slot
      (Face.signed σ B.height) (J₀ B.metric) ⟪-β.p,(1/2:ℝ) • B.impulse⟫ := by
  have hv := variation B (ScalarPart.empty P u) σ β J₀ m h hB (constant 0)
  simpa only [delta,face,fee,FarField.price,ScalarPart.empty,slope_empty,empty_metric,
    smul_zero,zero_mul,add_zero,zero_add] using hv

lemma only_scalar (h : RegularArea J₀) (hF : Bdd F.slot) :
    Direction (space P u σ β J₀ m) (2 * kappa m) F.slot
      ((4:ℝ) • Face.slopeAt d F.value) (J₀ (Conformal.metric F.value))
      (F.weight * P.price β + F.pole * (β.γ * 2)) := by
  have hv := variation (Bulk.empty e d P.forcing) F σ β J₀ m h (constant 0) hF
  have hz : Face.signed σ 0 = 0 := by funext y; simp [Face.signed]
  simpa only [delta,face,fee,FarField.price,Bulk.empty,hz,smul_zero,inner_zero_right,
    add_zero,zero_add] using hv

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
