import JSPPenrose.NormalizeMomentum

/-! Recovery of the entire end from one conformal and three spatial multiplier identities. -/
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


structure Pairings (e : AsymptoticEnd X) (R : Potentials d) (b : Boost) : Prop where
  scalar : ∃ f, Scalar e f coulomb ∧ Integrable (conformalPair R f) d.volume ∧
    8 * (∫ x, conformalPair R f x ∂d.volume) = 16 * Real.pi * b.γ * 2
  vector : ∀ i, ∃ A : Dyads X, Dyads.Matches e d A (spatialDirection i) ∧
    Integrable (A.pairing R) d.volume ∧
    2 * (∫ x, A.pairing R x ∂d.volume) =
      16 * Real.pi * ⟪-b.p,(1/2:ℝ) • spatialDirection i⟫

variable [ConnectedSpace X] {b : Boost}

theorem normalize_integrals (B : Twist.End e d) (H : Equations R) (nn : ∀ x, 0 ≤ R.u x)
    (P₀ : Pairings e R b) : StationaryEnd e R b.γ (-b.p) := by
  obtain ⟨t,v,h,k⟩ := physical_limit B.decay H nn
  have hp : 4 * Real.pi ≠ 0 := by positivity
  have ht : t = b.γ := by
    obtain ⟨f,hf,hi,he⟩ := P₀.scalar
    have ha := tendsto_nhds_unique (energy_flux B.decay h k) (conformal_limit B H hf hi)
    exact mul_left_cancel₀ hp (by linarith only [he,ha])
  have hv (i : I₃) : ⟪spatialDirection i,v⟫ = ⟪spatialDirection i,-b.p⟫ := by
    obtain ⟨A,hA,hi,he⟩ := P₀.vector i
    have ha := tendsto_nhds_unique (momentum_flux B.decay k (spatialDirection i))
      (Dyads.momentum_limit B H hA hi)
    rw [real_inner_smul_right,real_inner_comm] at he
    exact mul_left_cancel₀ hp (by linarith only [he,ha])
  have he : v = -b.p := by
    ext i
    simpa [dot_components,spatialDirection,Pi.single_apply] using hv i
  subst t
  subst v
  exact ⟨B,b.future,by rw [norm_neg,b.shell];ring,h,k⟩

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
