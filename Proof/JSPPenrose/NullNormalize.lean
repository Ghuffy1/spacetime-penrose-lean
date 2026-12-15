import JSPPenrose.NullPairings
import JSPPenrose.NormalizeIdentity

/-! Normalization of lapse and shift even for a null supporting covector. -/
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

open Moments Moments.Velocity.Mixed
variable [ConnectedSpace X] {u : X → ℝ} {A : Feasible.Potential e d} {w : SpatialPoint}
theorem light_normalize (N : Separation.Multipliers (Light.variations A u w))
    (B : Twist.End e d) (H : Twist.Adjoint R)
    (J : Moments.Interior A.forcing N.active R) (hu : Scalar e u coulomb) :
    Falloff (R.u ∘ e.chart.symm) 1 ∧ Falloff (𝐶.vectorInCoordinates R.Y) (-w) := by
  rcases B with ⟨hd,hc⟩
  have B : Twist.End e d := ⟨hd,hc⟩
  obtain ⟨t,v,h,k⟩ := physical_limit hd H.equations H.nonnegative
  have hp : 4 * Real.pi ≠ 0 := by positivity
  have ht : t = 1 := by
    obtain ⟨hi,he⟩ := Light.scalar_pair N hu hd hc H J hu
    have ha := tendsto_nhds_unique (energy_flux hd h k) (conformal_limit B H.equations hu hi)
    exact mul_left_cancel₀ hp (by linarith only [he,ha])
  have hv (i : I₃) : ⟪spatialDirection i,v⟫ = ⟪spatialDirection i,-w⟫ := by
    obtain ⟨Z,hZ⟩ := Dyads.build hd (spatialDirection i)
    obtain ⟨hi,he⟩ := Light.vector_pair N hu hd hc H J hZ
    have ha := tendsto_nhds_unique (momentum_flux hd k (spatialDirection i))
      (Dyads.momentum_limit B H.equations hZ hi)
    rw [real_inner_smul_right,real_inner_comm] at he
    exact mul_left_cancel₀ hp (by linarith only [he,ha])
  have he : v = -w := by
    ext i
    simpa [dot_components,spatialDirection,Pi.single_apply] using hv i
  subst t
  subst v
  exact ⟨h,k⟩

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
