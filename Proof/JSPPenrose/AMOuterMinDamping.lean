import JSPPenrose.AMOuterMinCore
import JSPPenrose.AMOuterMinJets

/-! Finite derivative bounds for the perturbed second fundamental forms in a fixed chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

open Chart Curvature Curvature.Higher
variable {U : Set SpatialPoint} {n : ℕ}

def Damped (c : SmoothCoordinateChart M) (D : SmoothInitialData M)
    (U : Set SpatialPoint) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ i j : SpatialIndex, ∀ w : List SpatialIndex, w.length ≤ n →
    ∀ z ∈ U, |part w ((background c D).K i j) z| ≤ ε

theorem coordinate_damping (D : SmoothInitialData M) (hU : IsCompact U)
    (hc : U ⊆ c.chart.target) (hε : 0 < ε) (n : ℕ) :
    ∃ d > (0:ℝ), ∀ δ ∈ Icc (0:ℝ) d,
      Damped c (D.affineSecondFundamental δ 0) U n ε := by
  obtain ⟨d,hd,H⟩ := finite_damping
    (fun i δ => ∀ j : SpatialIndex, ∀ w : List SpatialIndex, w.length ≤ n →
      ∀ z ∈ U, |δ * part w ((background c D).K i j) z| ≤ ε)
    (fun i => finite_damping
      (fun j δ => ∀ w : List SpatialIndex, w.length ≤ n →
        ∀ z ∈ U, |δ * part w ((background c D).K i j) z| ≤ ε)
      (fun j => jet_damping hU (fun _ hz => tensor_germ D (hc hz) i j) hε n))
  refine ⟨d,hd,?_⟩
  intro δ hδ i j w hw z hz
  have he : (background c (D.affineSecondFundamental δ 0)).K i j =
      fun x => δ * (background c D).K i j x := by
    funext x
    change δ * (background c D).K i j x + 0 * c.metricInCoordinates D x i j = _
    rw [zero_mul,add_zero]
  rw [he,part_scale w _ (tensor_germ D (hc hz) i j)]
  exact H δ hδ i j w hw z hz

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
