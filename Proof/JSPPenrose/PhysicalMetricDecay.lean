import JSPPenrose.PhysicalRegularEnd
import JSPPenrose.ExteriorRegularComposition
import JSPPenrose.ExteriorTensorRate

/-! First-order decay of the physical metric with every rate below one and the background rate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {u : ℕ → P.Solution} {x : ℕ → SpatialPoint}


theorem LocalLimit.physical_germ (G : P.LocalLimit) (e : SmoothCoordinateChart M)
    {x : SpatialPoint} (hx : x ∈ e.chart.target) (i j : SpatialIndex) :
    (fun y => P.physical e G.F G.Z y i j) =ᶠ[𝓝 x]
      physicalEntry P.n P.positive i j ∘ (P.endFields e G.F G.Z).state := by
  filter_upwards [e.chart.open_target.mem_nhds hx] with y hy
  exact G.physical_entry e hy i j

theorem LocalLimit.physical_first_order (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (hrate : 1/2 < P.rate)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hq₂ : q < P.rate) :
    TensorDecay 1 q (fun y => P.physical e G.F G.Z y - 1) := by
  have h := G.regular_end hp he hrate hq hq₁ hq₂
  have hy := (P.end_conditions e he).1
  refine tensor_first_order (hy.mono fun _ ha =>
    (G.physical_C2 hp e ha).differentiableAt (by norm_num)) ?_ ?_
  · intro i j
    have hs := (physical_smooth P.n P.positive i j).of_le (m:=1) (by simp)
    apply (h.value.smooth h.state hs).congr
    filter_upwards [hy] with y ht
    rw [G.physical_entry e ht i j,physical_flat]
  · intro i j k
    have hs := (physical_smooth P.n P.positive i j).of_le (m:=1) (by simp)
    apply (h.derivative_rate hs k).congr
    filter_upwards [hy] with y ht
    unfold partialD
    rw [(G.physical_germ e ht i j).fderiv_eq]
    rfl

end JSPPenrose.FixedProfileJet.ExhaustionData
