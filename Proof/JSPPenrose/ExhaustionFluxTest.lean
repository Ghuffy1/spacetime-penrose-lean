import JSPPenrose.ExhaustionFluxState
import JSPPenrose.ExhaustionChartTransition

/-! Limit of the second flux paired with the differential of a smooth test function. -/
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

variable {P}

theorem LocalLimit.chartFlux_moving (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {K : Set SpatialPoint} (ht : K ⊆ c.chart.target) (k : SpatialIndex) :
    MovingLimit K (fun n => P.chartFlux c (G.u n).F (G.u n).Z k) (P.chartFlux c G.F G.Z k) := by
  intro φ hφ y hy x hx lim
  let p := c.chart.symm x
  obtain ⟨e,_,h0,_,src,zero,hg,_⟩ := exists_slope_aligned_normal_chart data
    (fun _ : M => (0:ℝ)) p (P.geom.interior p) mdifferentiableAt_const
  obtain ⟨R,hR,_,hf,hz⟩ := G.normal_jets e h0 hg
  have hit : e.chart (c.chart.symm x) ∈ ball 0 R := by
    rw [show e.chart (c.chart.symm x) = 0 from zero]
    exact mem_ball_self hR
  have a := JetConvergence.transition c e hf (ht hx) src hit hφ lim
  have b := JetConvergence.transition c e hz (ht hx) src hit hφ lim
  have h := (lim.prodMk_nhds (b.1.prodMk_nhds a.2)).prodMk_nhds b.2
  rw [P.chartFlux_eq c G.F G.Z k (ht hx)]
  apply ((P.continuousAt_testFluxState c k _ (ht hx)).tendsto.comp h).congr
  exact fun n => (P.chartFlux_eq c _ _ k (ht (hy n))).symm

theorem LocalLimit.flux_test (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {K : Set SpatialPoint} (hc : IsCompact K) (ht : K ⊆ c.chart.target)
    (φ : SpatialPoint → ℝ) (hφ : ContDiff ℝ (⊤:ℕ∞) φ) :
    Tendsto (fun n => ∑ k, ∫ x in interior K,
      P.chartFlux c (G.u n).F (G.u n).Z k x * partialDerivative k φ x) atTop
      (𝓝 (∑ k, ∫ x in interior K, P.chartFlux c G.F G.Z k x * partialDerivative k φ x)) := by
  apply tendsto_finsetSum
  intro k _
  have h : Continuous (partialDerivative k φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hh : MovingLimit K (fun n x => P.chartFlux c (G.u n).F (G.u n).Z k x * partialDerivative k φ x)
      (fun x => P.chartFlux c G.F G.Z k x * partialDerivative k φ x) :=
    fun ψ hψ y hy x hx lim =>
      (G.chartFlux_moving c ht k ψ hψ y hy x hx lim).mul ((h.tendsto x).comp lim)
  apply hh.integral hc isOpen_interior.measurableSet interior_subset
  filter_upwards [(G.all_chart_equations c hc ht).2] with n hn
  exact ((P.continuous_chartFlux c _ _ k ht
    (fun x hx => (hn x hx).1.of_le (by norm_num))
    (fun x hx => (hn x hx).2.1)).mono interior_subset).mul h.continuousOn

end JSPPenrose.FixedProfileJet.ExhaustionData
