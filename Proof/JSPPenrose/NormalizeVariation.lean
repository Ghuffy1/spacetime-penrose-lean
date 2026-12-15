import JSPPenrose.NormalizeSupport

/-! End terms of the multiplier identity for smooth variations preserving the boundary data. -/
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


local notation "𝒈" => e.metricInCoordinates d
local notation "𝒌" => e.tensorInCoordinates d
variable {s : ℝ}

structure EndVariations (e : AsymptoticEnd X) (R : Potentials d)
    (q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)) (b : Boost) : Prop where
  conformal : ∀ (f : X → ℝ) (h : Scalar e f coulomb) (c : ℝ),
    ExactPath e b d q (scalarPath d f h.smooth) c →
    Integrable (conformalPair R f) d.volume ∧
      8 * (∫ x, conformalPair R f x ∂d.volume) = 16 * Real.pi * c
  spatial : ∀ (A : Dyads X) (p : SpatialPoint), Dyads.Matches e d A p → ∀ c,
    ExactPath e b d q (fun s D₀ => D₀ = A.family d s) c →
    Integrable (A.pairing R) d.volume ∧
      2 * (∫ x, A.pairing R x ∂d.volume) = 16 * Real.pi * c

lemma EndVariations.pairings {q : ADMCharges 𝒈 𝒌} {b : Boost} (h : EndVariations e R q b)
    (hd : e.HasRequiredDecay d) : Pairings e R b := by
  constructor
  · obtain ⟨L,hL,J⟩ := ((eventually_gt_atTop (3:ℝ)).and (large_cutoffs hd)).exists
    have hs := scalar (show 0 < L by linarith) J coulomb_smooth
    obtain ⟨hi,he⟩ := h.conformal _ hs _ (scalar_exact hd b q hs (scalar_small e hL))
    exact ⟨_,hs,hi,he.trans (by ring)⟩
  intro i
  obtain ⟨A,hA⟩ := Dyads.build hd (spatialDirection i)
  exact ⟨A,hA,h.spatial A _ hA _ (spatial_exact hA b q)⟩

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
