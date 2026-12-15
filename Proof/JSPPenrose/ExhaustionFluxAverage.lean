import JSPPenrose.ExhaustionRadialAction
import JSPPenrose.FluxPolar
import JSPPenrose.FluxAverage

/-! Each annular flux average is exactly the intrinsic integral on the corresponding end. The average converges at every sufficiently large radius. -/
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

local instance ExhaustionFluxAverageMeas : MeasurableSpace M := borel M
local instance ExhaustionFluxAverageBorel : BorelSpace M := ⟨rfl⟩
variable {P}

open FluxCutoff

theorem LocalLimit.end_action (G : P.LocalLimit) (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) {R d : ℝ}
    (hR : P.baseRadius < R) (hd : 0 < d) :
    (∫ p in e.chart.source, -G.action (P.radialCutoff R d) p ∂data.volume) =
      ∫ t in Icc R (R+d), kernel R d t * G.outFlux e t := by
  have src : e.chart.symm '' e.chart.target = e.chart.source := e.chart.symm.image_source_eq_target
  have reg : Continuous (fun p => -G.action (P.radialCutoff R d) p) :=
    (G.action_continuous (P.cutoff_smooth hR.le hd)).neg
  rw [← src,response_chart_integral e data (fun p _ => P.geom.interior p) _
    e.chart.open_target Subset.rfl _ (reg.comp_continuousOn e.chart.continuousOn_symm)]
  refine Eq.trans ?_ (taper_polar P.baseRadius_pos.le hR hd (G.radial_continuous e he))
  have van (x : SpatialPoint) (hx : x ∉ e.chart.target) :
      kernel R d ‖x‖ * G.radialCurrent e x = 0 := by
    rw [kernel_out hd (fun h => hx (P.end_point e he (hR.le.trans h.1))),zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero van]
  exact setIntegral_congr_fun e.chart.open_target.measurableSet fun _ h =>
    G.radial_action e he hR.le hd h

theorem LocalLimit.end_action_limit (G : P.LocalLimit) (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) {R : ℝ}
    (hR : P.baseRadius < R) :
    Tendsto (fun d : ℝ => ∫ p in e.chart.source, -G.action (P.radialCutoff R d) p ∂data.volume)
      (𝓝[>] 0) (𝓝 (G.outFlux e R)) := by
  have hc : ContinuousOn (G.outFlux e) (Ioi P.baseRadius) :=
    sphere_continuous P.baseRadius_pos.le (G.radial_continuous e he)
  apply (limit_average hR hc).congr'
  filter_upwards [self_mem_nhdsWithin] with d hd using (G.end_action e he hR hd).symm

theorem LocalLimit.action_split (G : P.LocalLimit) {R d : ℝ}
    (hR : P.baseRadius < R) (hd : 0 < d) :
    -(∫ p, G.action (P.radialCutoff R d) p ∂data.volume) =
      (∫ p in P.c.chart.source, -G.action (P.radialCutoff R d) p ∂data.volume) +
        ∫ p in P.b.chart.source, -G.action (P.radialCutoff R d) p ∂data.volume := by
  have hi : Integrable (fun p => -G.action (P.radialCutoff R d) p) data.volume :=
    (G.integrable_action (P.cutoff_smooth hR.le hd) (P.cutoff_compact R hd)).neg
  rw [← integral_neg,← setIntegral_union P.geom.disjoint P.b.chart.open_source.measurableSet
    hi.integrableOn hi.integrableOn]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  rw [G.action_const (P.cutoff_core hR.le hd hp),neg_zero]

end JSPPenrose.FixedProfileJet.ExhaustionData
