import JSPPenrose.ExteriorSecondChain
import JSPPenrose.PhysicalThirdRate
import JSPPenrose.PhysicalMetricDecay
import JSPPenrose.PhysicalIntrinsicEnds

/-! Second-order decay of the physical metric in each chart with third-order background decay. -/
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


theorem LocalLimit.state_second (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    (hrate : 1/2 < P.rate) {s : ℝ} (hs : 1/2 < s)
    (hg : TensorDecay 3 s (fun x => e.metricInCoordinates data x - 1))
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hq₂ : q < P.rate) :
    let U := P.endFields e G.F G.Z
    SlowJet (fun y => ‖y‖) (fun _ => U.state) (flat 0) ∧ ∀ i,
      SlowRate (fun y => ‖y‖) (q+1) (fun y => fderiv ℝ U.state y (spatialDirection i)) := by
  obtain ⟨C,_,hC⟩ := G.end_third_rate hp he hrate hs hg
  exact state_second_rate (G.regular_end hp he hrate hq hq₁ hq₂) hq₁
    (P.end_conditions e he).2 hq₂ hC

theorem LocalLimit.physical_second_order (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    (hrate : 1/2 < P.rate) {s : ℝ} (hs : 1/2 < s)
    (hg : TensorDecay 3 s (fun x => e.metricInCoordinates data x - 1))
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hq₂ : q < P.rate) :
    TensorDecay 2 q (fun y => P.physical e G.F G.Z y - 1) := by
  have hy := (P.end_conditions e he).1
  obtain ⟨h,k⟩ := G.state_second hp he hrate hs hg hq hq₁ hq₂
  refine tensor_second_order (hy.mono fun _ hx => G.physical_C2 hp e hx)
    (G.physical_first_order hp he hrate hq hq₁ hq₂) ?_
  intro i j l m
  have ht := (physical_smooth P.n P.positive i j).of_le (m:=2) (by simp)
  apply (scaled_second_chain h k ht l m).congr
  filter_upwards [hy] with x hx
  have hh : partialD m (fun y => P.physical e G.F G.Z y i j) =ᶠ[𝓝 x]
      partialD m (physicalEntry P.n P.positive i j ∘ (P.endFields e G.F G.Z).state) := by
    filter_upwards [e.chart.open_target.mem_nhds hx] with y hy'
    unfold partialD
    rw [(G.physical_germ e hy' i j).fderiv_eq]
  exact (congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (spatialDirection l)) hh.fderiv_eq).symm

theorem LocalLimit.deformed_second_order (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    (hrate : 1/2 < P.rate) {s : ℝ} (hs : 1/2 < s)
    (hg : TensorDecay 3 s (fun x => e.metricInCoordinates data x - 1))
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hq₂ : q < P.rate) :
    TensorDecay 2 q (fun y => e.metricInCoordinates (G.deformed hp) y - 1) :=
  G.deformed_decay hp he (G.physical_second_order hp he hrate hs hg hq hq₁ hq₂)

end JSPPenrose.FixedProfileJet.ExhaustionData
