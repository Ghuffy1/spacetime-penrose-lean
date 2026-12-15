import JSPPenrose.NormalizeEnergy
import JSPPenrose.BoostParameters

/-! Uniqueness of the time and spatial coefficients from the two classes of limiting pairings. -/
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

structure ChargeTests (e : AsymptoticEnd X) (R : Potentials d) (b : Boost) : Prop where
  scalar : Tendsto (flux (energy e R)) atTop (𝓝 (4 * Real.pi * b.γ))
  vector : ∀ p, Tendsto (flux (momentum e R p)) atTop (𝓝 (4 * Real.pi * ⟪p,-b.p⟫))

variable {b : Boost}

theorem normalize (hd : Twist.End e d) (H : Twist.Equations R) (nn : ∀ x, 0 ≤ R.u x)
    (B : ChargeTests e R b) : StationaryEnd e R b.γ (-b.p) := by
  obtain ⟨t,v,h,k⟩ := physical_limit hd.decay H nn
  have hp : 4 * Real.pi ≠ 0 := by positivity
  have ht : t = b.γ := mul_left_cancel₀ hp
    (tendsto_nhds_unique (energy_flux hd.decay h k) B.scalar)
  have hv (p : E) : ⟪p,v⟫ = ⟪p,-b.p⟫ := mul_left_cancel₀ hp
    (tendsto_nhds_unique (momentum_flux hd.decay k p) (B.vector p))
  have he : v = -b.p := by
    have hj : ⟪v - -b.p,v - -b.p⟫ = 0 := by rw [inner_sub_right,hv,sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hj)
  subst t
  subst v
  exact ⟨hd,b.future,by rw [norm_neg,b.shell];ring,h,k⟩

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
