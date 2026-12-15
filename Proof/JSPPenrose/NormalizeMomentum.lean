import JSPPenrose.NormalizeDyads

/-! The trace-reversed test yields the spatial charge pairing. -/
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


namespace Dyads
variable {A : Dyads X}

def Matches (e : AsymptoticEnd X) (d : SmoothInitialData X) (A : Dyads X) (p : E) :=
  ∀ᶠ z in 𝓕, ∀ v w, A.formAt d (e.chart.symm z)
    (e.toSmoothCoordinateChart.inverseDifferential z v) (e.toSmoothCoordinateChart.inverseDifferential z w) = ⟪stress p (Mean.force 1 z) v,w⟫

omit [T2Space X] in
lemma physical (R : Potentials d) (h : Matches e d A p) :
    density e d (A.field R) =ᶠ[𝓕] momentum e R p := by
  filter_upwards [h,far_target e] with z hz ht
  apply density_from_pairing ht
  intro w
  rw [field_inner]
  have he := hz (𝐶.vectorInCoordinates R.Y z) w
  rw [𝐶.inverseDifferential_vectorInCoordinates _ ht] at he
  exact he

theorem momentum_limit [ConnectedSpace X] (B : Twist.End e d) (H : Equations R)
    (h : Matches e d A p) (hi : Integrable (A.pairing R) d.volume) :
    Tendsto (flux (momentum e R p)) atTop (𝓝 (∫ x, A.pairing R x ∂d.volume)) := by
  rw [← A.divergence H] at hi ⊢
  exact divergence_limit B (A.regular R) (A.field_zero R) hi (physical R h)

end Dyads
end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
