import JSPPenrose.ExhaustionSourceGrowth
import JSPPenrose.ExhaustionHessianError

/-! At every point of Hessian convergence the density times the full second source converges, including the penalty. -/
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


def jetSource (c : SmoothCoordinateChart M) (x : SpatialPoint) (j : FixedProfileJet.Input) : ℝ :=
  let p := c.chart.symm x
  c.volumeDensity data x * FixedProfileJet.scalarLoad (c.metricInCoordinates data x)⁻¹
    (c.tensorInCoordinates data x) P.n P.positive 0 P.δ P.τ P.ε P.size (P.ρ p)
    (P.weight 4 p) (P.weight (2*P.β) p) P.penalty j

omit [T2Space M] in
theorem continuous_jetSource (c : SmoothCoordinateChart M) (x : SpatialPoint) :
    Continuous (P.jetSource c x) := by
  let p := c.chart.symm x
  exact continuous_const.mul (FixedProfileJet.continuous_loads
    (fun _ => (c.metricInCoordinates data x)⁻¹) (fun _ => c.tensorInCoordinates data x)
    (id : FixedProfileJet.Input → FixedProfileJet.Input) P.n P.positive
    (fun _ => 0) P.δ P.τ P.ε P.size (fun _ => P.ρ p) (fun _ => P.weight 4 p)
    (fun _ => P.weight (2*P.β) p) P.penalty (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) continuous_const continuous_const continuous_id continuous_const
    continuous_const continuous_const continuous_const P.pen
    continuous_const continuous_const continuous_const continuous_const continuous_const).1

omit [T2Space M] in
theorem weighted_eq_jetSource (c : SmoothCoordinateChart M) {x : SpatialPoint}
    (ht : x ∈ c.chart.target) (F Z : M → ℝ)
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm x))
    (hz : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z (c.chart.symm x)) :
    c.weightedSource data (P.bulk F Z) x = P.jetSource c x (chartFirstJet c data F Z x) := by
  rw [chart_first_jet_eq_local_jet c data F Z x (c.scalar_contDiffAt_of_contMDiffAt_two F ht hf)]
  exact (original_chart_scalar_bulk c data F Z P.n 0 P.δ P.τ P.ε P.size P.positive
    P.ρ (P.weight 4) (P.weight (2*P.β)) P.penalty x ht hf hz).symm

variable {P}

theorem LocalLimit.weighted_point_limit (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {R : ℝ} (hf : JetConvergence (fun n => (G.u n).F ∘ c.chart.symm) (G.F ∘ c.chart.symm) R)
    (hz : JetConvergence (fun n => (G.u n).Z ∘ c.chart.symm) (G.Z ∘ c.chart.symm) R)
    {x : SpatialPoint} (ht : x ∈ c.chart.target) (hx : x ∈ ball 0 R)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hd : Tendsto (fun i => error ((G.u (s i)).F ∘ c.chart.symm)
      (G.F ∘ c.chart.symm) x) atTop (𝓝 0)) :
    Tendsto (fun i => c.weightedSource data (P.bulk (G.u (s i)).F (G.u (s i)).Z) x) atTop
      (𝓝 (c.weightedSource data (P.bulk G.F G.Z) x)) := by
  let p := c.chart.symm x
  have df := (hf.derivative.tendsto_at hx).comp hs
  have dz := (hz.derivative.tendsto_at hx).comp hs
  have dv := (hz.continuous_limit.tendsto_at hx).comp hs
  have hess := covariant_hessian_limit (c.metricInCoordinates data)
    (f:=fun i => (G.u (s i)).F ∘ c.chart.symm) (g:=G.F ∘ c.chart.symm) df hd
  have ev (i : SpatialIndex) : Continuous (fun d : SpatialPoint →L[ℝ] ℝ => d (spatialDirection i)) :=
    continuous_id.clm_apply continuous_const
  have hj : Tendsto (fun i => chartFirstJet c data (G.u (s i)).F (G.u (s i)).Z x) atTop
      (𝓝 (chartFirstJet c data G.F G.Z x)) := by
    unfold chartFirstJet
    refine dv.prodMk_nhds ((tendsto_pi_nhds.mpr ?_).prodMk_nhds
      ((tendsto_pi_nhds.mpr ?_).prodMk_nhds hess))
    · exact fun k => ((ev k).tendsto _).comp dz
    exact fun k => ((ev k).tendsto _).comp df
  rw [P.weighted_eq_jetSource c ht _ _ (G.first_equation.1 _) (G.regular.2 _)]
  apply (((P.continuous_jetSource c x).tendsto _).comp hj).congr'
  filter_upwards [hs.eventually (G.inside (isCompact_singleton (x := p)))] with i hi
  have hh := mem_interior_iff_mem_nhds.mp (hi (mem_singleton _))
  exact (P.weighted_eq_jetSource c ht _ _ ((G.u (s i)).equations.first_regular.contMDiffAt hh)
    ((G.u (s i)).equations.second_regular.contMDiffAt hh)).symm

end JSPPenrose.FixedProfileJet.ExhaustionData
