import JSPPenrose.PhysicalMetricDecay
import JSPPenrose.ExteriorADMIdentification

/-! Pointwise cancellation of the leading ADM flux of the limiting deformation with the physical outward current. -/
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


theorem LocalLimit.adm_error (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (hrate : 1/2 < P.rate) :
    EndSmall 2 (fun x => energyFluxIntegrand (P.physical e G.F G.Z) x -
      energyFluxIntegrand (e.metricInCoordinates data) x + 2 * G.radialCurrent e x) := by
  let U := P.endFields e G.F G.Z
  have h := G.regular_end hp he hrate (show (0:ℝ) < 1/2 by norm_num) (by norm_num) hrate
  have hdom := (P.end_conditions e he).1
  have hH : ∀ᶠ y in cocompact SpatialPoint, DifferentiableAt ℝ (P.physical e G.F G.Z) y :=
    hdom.mono fun _ hy => (G.physical_C2 hp e hy).differentiableAt (by norm_num)
  have ha := h.energy_error hH (hdom.mono fun _ hy => G.physical_germ e hy)
  have hb : EndSmall (1/2+(1/2+1)) (fun y => G.radialCurrent e y -
      4 * radialContraction (Exterior.grad U.z) y) := by
    apply h.radial_remainder.congr
    obtain ⟨r,_,outer⟩ := P.exterior_region e he
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop r] with y hy
    obtain ⟨hx,hk,_⟩ := outer _ hy
    have eq := P.chart_flux_representation e G.F G.Z hx hk
    exact congrArg (fun v : CartesianPoint =>
      (∑ i, v i * (y i/‖y‖)) - 4 * radialContraction (Exterior.grad U.z) y) eq.symm
  have hc := join_remainders ha hb
  rw [show (1/2:ℝ)+(1/2+1) = 2 by norm_num] at hc
  exact hc

end JSPPenrose.FixedProfileJet.ExhaustionData
