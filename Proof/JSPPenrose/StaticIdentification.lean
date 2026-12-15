import JSPPenrose.ConeCoordinates

/-! Isotropic Schwarzschild coordinates for the entire positive static region. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000

namespace Static
variable {P : Static M} {m : ℝ}

/-- Metric and lapse of the spatial Schwarzschild exterior in isotropic coordinates. -/
structure Isotropic (P : Static M) (m : ℝ) where
  chart : SmoothCoordinateChart M
  source : chart.chart.source = univ
  target : chart.chart.target = {v : SpatialPoint | m/2 < ‖v‖}
  radial : ∀ x, ‖chart.chart x‖ = P.radius m x
  lapse : ∀ x, P.L x = (1 - m/(2*‖chart.chart x‖))/(1 + m/(2*‖chart.chart x‖))
  metric : ∀ x (v w : SpatialTangent x), P.h.metric.inner x v w =
    (1 + m/(2*‖chart.chart x‖))^4 * inner ℝ (push chart x v) (push chart x w)

variable [SigmaCompactSpace M] [Nonempty M]

def identify (h : P.Calibrated m) (J : (cone P h).EuclideanEnd) : P.Isotropic m where
  chart := J.globalChart
  source := J.global_source
  target := J.global_target
  radial := J.global_radius
  lapse := by
    intro x
    rw [J.global_radius]
    exact P.isotropic_lapse h.mass x
  metric := by
    intro x v w
    rw [J.global_radius,← J.global_push]
    exact P.isotropic_metric h.mass x v w

end Static
namespace Ambient

variable {X : Type*} [TopologicalSpace X] [NoncompactSpace X] [SigmaCompactSpace M]
    {P : Static M} {m : ℝ} (B : Ambient P X ((1 / (4*m))^2))

include B in
theorem calibrate (hm : 0 < m) : P.Calibrated m :=
  ⟨hm,B.endpoints,B.gradient (by positivity)⟩

theorem static_exterior [Nonempty M] (hm : 0 < m)
    (J : (cone P (B.calibrate hm)).EuclideanEnd) :
    Set.range B.j = B.I ∧ Nonempty (P.Isotropic m) :=
  ⟨B.whole_interior (by positivity),⟨Static.identify (B.calibrate hm) J⟩⟩

end Ambient
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
