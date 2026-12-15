import JSPPenrose.ConformalData

/-! Data for a time-symmetric mass-two Schwarzschild equality example in isotropic coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)

/-- Euclidean exterior of the unit ball with the option of a separate compact flat component.
The chart x extends smoothly over the closed exterior. -/
structure Base (X : Type*) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] where
  flat : SmoothInitialData X
  e : AsymptoticEnd X
  C : Set X
  x : X → V
  clopen : IsClopen C
  rad : e.radius = 1
  core : e.compactSet = (I₃).boundary X ∪ Cᶜ
  chart : EqOn e.chart x e.chart.source
  regular : ContMDiff (𝓡∂ 3) 𝓘(ℝ,V) ∞ x
  proper : IsProperMap x
  bij : BijOn x C {z : V | 1 ≤ ‖z‖}
  boundary : (I₃).boundary X = C ∩ {p | ‖x p‖ = 1}
  other : ∃ a : V, ‖a‖ = 1 ∧ ∀ p ∉ C, x p = a
  timeSymmetric : ∀ p, flat.secondFundamentalForm p = 0
  inner : ∀ p ∈ C, ∀ v w : SpatialTangent p,
    flat.metric.inner p v w = ⟪δ x p v, δ x p w⟫
  localFlat : ∀ p ∉ C, ∃ c : SmoothCoordinateChart X, p ∈ c.chart.source ∧
    ∀ z ∈ c.chart.target, c.metricInCoordinates flat z = 1

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X]

namespace Base
variable (B : Base X)

theorem one_le (p : X) : 1 ≤ ‖B.x p‖ := by
  by_cases h : p ∈ B.C
  · exact B.bij.mapsTo h
  obtain ⟨a,ha,he⟩ := B.other
  exact (by rw [he p h,ha])

theorem pos (p : X) : 0 < ‖B.x p‖ := lt_of_lt_of_le zero_lt_one (B.one_le p)

def u (p : X) : ℝ := 1 + ‖B.x p‖⁻¹

theorem u_pos (p : X) : 0 < B.u p := add_pos zero_lt_one (inv_pos.mpr (B.pos _))

theorem smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ B.u := by
  have hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun p => ‖B.x p‖) :=
    fun p => (contDiffAt_norm ℝ (norm_pos_iff.mp (B.pos p))).contMDiffAt.comp p (B.regular p)
  exact contMDiff_const.add (hs.inv₀ fun p => (B.pos p).ne')

def d : SmoothInitialData X := B.flat.conformal B.u B.smooth B.u_pos

theorem metric {p : X} (hp : p ∈ B.C) (v w : SpatialTangent p) :
    B.d.metric.inner p v w = B.u p ^ 4 * ⟪δ B.x p v, δ B.x p w⟫ := by
  rw [d, SmoothInitialData.conformal_metric_inner,B.inner p hp]

theorem K (p : X) : B.d.secondFundamentalForm p = 0 := by
  ext v w
  change B.u p ^ 2 * B.flat.secondFundamentalForm p v w = 0
  rw [B.timeSymmetric]
  exact mul_zero _

end Base

end SchwarzExample

end JSPPenrose.FixedProfileJet.ExhaustionData
