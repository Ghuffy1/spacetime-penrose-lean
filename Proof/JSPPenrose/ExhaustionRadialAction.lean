import JSPPenrose.ExhaustionFluxCutoff
import JSPPenrose.ExhaustionGlobalBalance

/-! Coordinate contraction of the global test against the outward flux. The determinant factor is applied exactly once. -/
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


open FluxCutoff

theorem taper_partial {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (k : SpatialIndex) (x : SpatialPoint) :
    partialDerivative k (radialTest (taper R d)) x = deriv (taper R d) ‖x‖ * (x k / ‖x‖) := by
  by_cases hx : x = 0
  · subst x
    have h : radialTest (taper R d) =ᶠ[𝓝 (0:SpatialPoint)] fun _ => 1 := by
      filter_upwards [ball_mem_nhds (0:SpatialPoint) hR] with y hy
      exact taper_inner hd (by simpa using (mem_ball.mp hy).le)
    simp [partialDerivative,h.fderiv_eq]
  exact partialDerivative_radialTest ((taper_smooth R d).differentiable (by simp)) hx k

variable {P}

def LocalLimit.radialCurrent (G : P.LocalLimit) (e : SmoothCoordinateChart M) :=
  radialContraction (fun x i => P.chartFlux e G.F G.Z i x)

def LocalLimit.outFlux (G : P.LocalLimit) (e : SmoothCoordinateChart M) (R : ℝ) :=
  coordinateSphereIntegral R (G.radialCurrent e)

theorem LocalLimit.radial_continuous (G : P.LocalLimit) (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    (x : SpatialPoint) (hx : P.baseRadius < ‖x‖) : ContinuousAt (G.radialCurrent e) x :=
  continuousAt_radialContraction (field:=fun x i => P.chartFlux e G.F G.Z i x)
    (fun i => (G.chartFlux_continuous e i).continuousAt
      (e.chart.open_target.mem_nhds (P.end_point e he hx.le)))
    (norm_pos_iff.mp (P.baseRadius_pos.trans hx))

theorem LocalLimit.radial_action (G : P.LocalLimit) (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) {R d : ℝ}
    (hR : P.baseRadius ≤ R) (hd : 0 < d) {x : SpatialPoint} (hx : x ∈ e.chart.target) :
    e.volumeDensity data x * (-G.action (P.radialCutoff R d) (e.chart.symm x)) =
      kernel R d ‖x‖ * G.radialCurrent e x := by
  have eq : P.radialCutoff R d ∘ e.chart.symm =ᶠ[𝓝 x] radialTest (taper R d) := by
    filter_upwards [e.chart.open_target.mem_nhds hx] with y hy
    rw [Function.comp_apply,P.cutoff_on e he _ _ (e.chart.map_target hy),e.chart.right_inv hy]
    rfl
  rw [mul_neg,G.action_chart e hx ((P.cutoff_smooth hR hd _).mdifferentiableAt (by simp))]
  have h (i : SpatialIndex) : partialDerivative i (P.radialCutoff R d ∘ e.chart.symm) x =
      deriv (taper R d) ‖x‖ * (x i / ‖x‖) := by
    rw [← taper_partial (P.baseRadius_pos.trans_le hR) hd i x]
    exact congrArg (fun a : SpatialPoint →L[ℝ] ℝ => a (spatialDirection i)) eq.fderiv_eq
  simp only [h,kernel,LocalLimit.radialCurrent,radialContraction,← Finset.sum_neg_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end JSPPenrose.FixedProfileJet.ExhaustionData
