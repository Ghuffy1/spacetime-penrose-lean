import JSPPenrose.NormalizeAtom
import JSPPenrose.NormalizeConformalFlux

/-! Symmetric trace-reversed variations and their momentum constraint pairing. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
local notation "𝓕" => cocompact SpatialPoint
variable {x y z p v : E} {L t r c : ℝ}


open AsymptoticEnd EndJet SmoothInitialData Asymptotics
variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {R : Potentials d}
local notation "𝐶" => e.toSmoothCoordinateChart
local notation "𝑢" => R.u ∘ e.chart.symm
local notation "𝑌" => e.toSmoothCoordinateChart.vectorInCoordinates R.Y
local notation "ρ" => e.toSmoothCoordinateChart.volumeDensity d
local notation "𝑔" => form e.toSmoothCoordinateChart d
local notation "𝑘" => tensorForm e.toSmoothCoordinateChart d


open Twist.FlatTest
variable [T2Space X]
attribute [local instance] normalMeasurable normalBorel

variable {V : SpatialVectorField X} {x₀ : X}
local notation "δ" => mvfderiv (I := 𝓡∂ 3)

variable {f g : X → ℝ} {a : E → ℝ}
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {U W : SpatialVectorField X} {p₀ : X}
local notation "I₃" => SpatialIndex


structure Dyads (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] where
  left : I₃ → SpatialVectorField X
  right : I₃ → SpatialVectorField X
  smooth₁ : ∀ i, Regular (left i)
  smooth₂ : ∀ i, Regular (right i)
  zero : ∀ i x, x ∈ (𝓡∂ 3).boundary X → left i x = 0

namespace Dyads
variable (A : Dyads X)

def formAt (d : SmoothInitialData X) (x : X) (v w : SpatialTangent x) :=
  ∑ i, (d.metric.inner x (A.left i x) v * d.metric.inner x (A.right i x) w +
    d.metric.inner x (A.right i x) v * d.metric.inner x (A.left i x) w)

def field (R : Potentials d) : SpatialVectorField X :=
  fun x => ∑ i, atom R (A.left i) (A.right i) x

def pairing (R : Potentials d) (x : X) := ∑ i, atomPair R (A.left i) (A.right i) x

omit [T2Space X] in
lemma regular (R : Potentials d) : Regular (A.field R) := fun x =>
  ContMDiffAt.sum_section fun i _ => atom_regular R (A.smooth₁ i) (A.smooth₂ i) x

omit [T2Space X] in
lemma field_zero (R : Potentials d) (x : X) (hx : x ∈ (𝓡∂ 3).boundary X) :
    A.field R x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  change pair d (A.left i) R.Y x • A.right i x + pair d (A.right i) R.Y x • A.left i x = 0
  rw [pair,A.zero i x hx,map_zero,zero_apply,zero_smul,smul_zero,add_zero]

omit [T2Space X] in
lemma field_inner (R : Potentials d) (x : X) (v : SpatialTangent x) :
    d.metric.inner x (A.field R x) v = A.formAt d x (R.Y x) v := by
  simp only [field,atom,term,Pi.add_apply,formAt,map_sum,sum_apply,map_add,add_apply]
  apply Finset.sum_congr rfl
  intro i _
  change d.metric.inner x (pair d (A.left i) R.Y x • A.right i x) v +
    d.metric.inner x (pair d (A.right i) R.Y x • A.left i x) v = _
  rw [map_smul,map_smul,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  rfl

lemma divergence (H : Equations R) :
    d.vectorDivergence (A.field R) = A.pairing R := by
  funext x
  unfold field
  rw [d.vectorDivergence_sum (fun i => atom R (A.left i) (A.right i))
    (fun i => atom_regular R (A.smooth₁ i) (A.smooth₂ i) x)]
  exact Finset.sum_congr rfl fun i _ => div_atom H (A.smooth₁ i) (A.smooth₂ i) x

end Dyads
end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
