import JSPPenrose.AMOuterTransverseTensor

/-! Projection to the orthogonal complement of the physical shift. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 105000



local notation "ι₃" => (𝓡∂ 3)
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "∂₃" => mvfderiv (I:=𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
variable {e : AsymptoticEnd X} {L : ℝ} {y : E} {p : X}
    {ℓ : Λ} {u : ℝ} {v : E}

namespace Transverse

open scoped Develop.Instances RealInnerProductSpace Matrix.Norms.Elementwise
open Develop Asymptotics
local notation "𝓕" => cocompact SpatialPoint
local notation "B" => Develop.Form SpatialPoint
local notation "D" => fderiv ℝ
local notation "C" => e.toSmoothCoordinateChart
variable {ρ : ℝ} {w a b t : E}

variable (c : SmoothCoordinateChart X) (R : Potentials d)

def pair (a y : E) := SmoothFlow.dual c d R.Y y a

lemma projection (hy : y ∈ c.chart.target) (hw : pair c R w y ≠ 0)
    (ht : ∀ x a b, d.metric.inner x (R.Y x) a = 0 → d.metric.inner x (R.Y x) b = 0 →
      ∀ z, d.secondFundamentalDerivative x a b z = d.secondFundamentalDerivative x b a z)
    (a b t : E) :
    pair c R w y * codazzi c d a b t y =
      pair c R a y * codazzi c d w b t y + pair c R b y * codazzi c d a w t y := by
  let P (v : E) := pair c R w y • v + (-pair c R v y) • w
  have hP (v : E) : d.metric.inner (c.chart.symm y) (R.Y (c.chart.symm y))
      (c.inverseDifferential y (P v)) = 0 := by
    rw [← dual_at c d R.Y hy]
    simp only [P,pair,map_add,map_smul,smul_eq_mul]
    ring
  have h := ht _ _ _ (hP a) (hP b) (c.inverseDifferential y t)
  apply mul_left_cancel₀ hw
  simp only [P,map_add,map_smul,secondFundamentalDerivative_add_direction,
    secondFundamentalDerivative_smul_direction,add_apply,smul_apply,smul_eq_mul] at h
  unfold codazzi covariant
  linear_combination h

end Transverse

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
