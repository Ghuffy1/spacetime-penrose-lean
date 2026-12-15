import JSPPenrose.GapMetricTransport
import JSPPenrose.GapMetricJump

/-! Uniform conformal transports with the prescribed row for a smooth chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior Matrix
open scoped Matrix.Norms.Elementwise RealInnerProductSpace
namespace SupportGap

variable {G H Y T P Q : CovariantTensor} {u v w : CartesianPoint} {b a t : ℝ}

variable {x y a₀ n : SpatialPoint} {R r L C δ : ℝ}
    {g : TensorField} {A : Set SpatialPoint}


variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M} {c : SmoothCoordinateChart M}

theorem chart_transport (data : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (a₀ : SpatialPoint) (hA : IsCompact A) (hv : Convex ℝ A) (ho : A ⊆ c.chart.target) (R : ℝ) :
    let g := c.metricInCoordinates data
    ∃ C > (0:ℝ), ∃ d > (0:ℝ), ∀ x ∈ A, ∀ y ∈ A, ∀ n : SpatialPoint, ‖n‖ = 1 →
      ∀ t ∈ Ioc (0:ℝ) d, dist y x ≤ t*R^2 →
        ∃ (Q : CovariantTensor) (a : ℝ), ‖Q‖ ≤ C ∧ |a| ≤ C ∧
        Qᵀ *ᵥ n.ofLp = rowData a₀ x ∧ stepMatrix Q t * (g x)⁻¹ * (stepMatrix Q t)ᵀ =
          (1+t*a)^2 • (g y)⁻¹ := by
  intro g
  obtain ⟨N,hN⟩ := compact_metric_step (data := data) hA hv ho
  have hp : ∀ x ∈ A, (g x).PosDef := fun x hx => c.metricInCoordinates_posDef data (ho hx)
  have hg : ContinuousOn g A := fun x hx =>
    (c.metricInCoordinates_contDiffAt data (ho hx)).continuousAt.continuousWithinAt
  obtain ⟨C,hC,d,hd,hs⟩ := metric_transport a₀ hA hg hN.continuousOn hp ((N:ℝ)*R^2)
  refine ⟨C,hC,d,hd,?_⟩
  intro x hx y hy n hn t ht h
  obtain ⟨T,hT,hsym,he⟩ := metric_jump hp hN hx hy ht.1 h
  rw [he]
  exact hs x hx n hn T hT hsym t (by rw [abs_of_pos ht.1]; exact ht.2)

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
