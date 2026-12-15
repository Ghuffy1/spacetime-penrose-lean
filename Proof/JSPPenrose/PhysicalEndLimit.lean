import JSPPenrose.PhysicalHeightDecay

/-! Both limiting equations on the ends in the variables used by the finite-cut derivative argument. -/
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


theorem LocalLimit.end_trace (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {y : SpatialPoint} (ht : y ∈ c.chart.target) (hK : c.tensorInCoordinates data y = 0) :
    let U := P.endFields c G.F G.Z
    L (P.endParameters.A U) U.f y = P.endParameters.firstRhs U y := by
  intro U
  have tr := G.system_trace c ht
  change FixedProfileJet.traceValue (c.metricInCoordinates data y)⁻¹ (c.tensorInCoordinates data y)
    P.n P.positive (chartFirstJet c data G.F G.Z y) = P.τ * G.F (c.chart.symm y) at tr
  rw [hK] at tr
  exact P.endParameters.first_eq U tr

theorem LocalLimit.solves_end (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {y : SpatialPoint} (ht : y ∈ c.chart.target)
    (hK : ∀ᶠ v in 𝓝 y, c.tensorInCoordinates data v = 0) :
    P.endParameters.Solves (P.endFields c G.F G.Z) y := by
  have hf := G.C3_chart hp c ht
  refine ⟨c.metricInCoordinates_contDiffAt data ht,c.metricInCoordinates_posDef data ht,hf,
    c.scalar_contDiffAt_of_contMDiffAt_two G.Z ht (G.second_C2 hp _),?_,?_⟩
  · filter_upwards [c.chart.open_target.mem_nhds ht,hK] with v hv hk
    exact G.end_trace c hv hk
  let U := P.endFields c G.F G.Z
  have eq : (fun v i => P.chartFlux c G.F G.Z i v) =ᶠ[𝓝 y] coordinateFlux (P.endParameters.B U) U.z := by
    filter_upwards [c.chart.open_target.mem_nhds ht,hK] with v hv hk
    exact P.chart_flux_representation c G.F G.Z hv hk
  rw [← P.chart_bulk_representation c G.F G.Z (hf.of_le (by norm_num)) hK.self_of_nhds,
    ← G.classical_second hp c ht]
  unfold spatialDivergence
  rw [eq.fderiv_eq]

theorem LocalLimit.end_equations (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) :
    ∀ᶠ y in cocompact SpatialPoint,
      P.endParameters.Solves (P.endFields e G.F G.Z) y ∧
      P.chartBulk e G.F G.Z y = P.endParameters.secondRhs (P.endFields e G.F G.Z) y := by
  obtain ⟨r,_,reg⟩ := P.exterior_region e he
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop r] with y hy
  obtain ⟨ht,hk,_⟩ := reg y hy
  refine ⟨G.solves_end hp e ht ?_,P.chart_bulk_representation e G.F G.Z
    ((G.C3_chart hp e ht).of_le (by norm_num)) hk⟩
  filter_upwards [continuous_norm.continuousAt.eventually_const_lt hy] with z hz
  exact (reg z hz).2.1

end JSPPenrose.FixedProfileJet.ExhaustionData
