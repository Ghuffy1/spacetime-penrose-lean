import JSPPenrose.ExhaustionZeroExtension
import JSPPenrose.ExhaustionHeightLimit

/-! Exponential decay of the first field uniformly in the cut radius and on the limiting double. -/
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


theorem cut_decay (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) :
    ∃ C > (0:ℝ), ∃ d > (0:ℝ), ∃ r > (0:ℝ), ∃ L : ℝ,
      ∀ u : P.Solution, L ≤ u.r → ∀ x : SpatialPoint, r < ‖x‖ →
        |u.zeroFirst (e.chart.symm x)| ≤ C * Real.exp (-(d*‖x‖)) := by
  obtain ⟨B,hB,L,h⟩ := P.global_bounds
  obtain ⟨r,hr,region⟩ := P.exterior_balls e he
  let g := e.metricInCoordinates data
  obtain ⟨d,hd,bd⟩ := EndBarrier.uniform_decay g P.n P.τ B P.positive P.hτ hB.le
  refine ⟨6*B,by positivity,d,hd,r,hr,L,?_⟩
  intro u hu x hx
  have H : ContinuousOn (u.zeroFirst ∘ e.chart.symm) (closedBall x (‖x‖/2)) :=
    u.continuous_zeroFirst.comp_continuousOn
      (e.chart.continuousOn_symm.mono (fun _ hy => (region x hx _ hy).1))
  have ub (p : M) : |u.zeroFirst p| ≤ B :=
    u.zeroFirst_bound hB.le (fun a ha => (h u hu a ha).1) p
  refine bd (u.zeroFirst ∘ e.chart.symm) (chartFirstJet e data u.F u.Z) x (hr.trans hx)
    H (fun _ _ => ub _) ?_
  intro z hz hn
  obtain ⟨ht,zero,hi,hg⟩ := region x hx z (ball_subset_closedBall hz)
  exact ⟨(e.metricInCoordinates_contDiffAt data ht).differentiableAt (by simp),
    e.metricInCoordinates_posDef data ht,hi,hg,u.zeroFirst_trace e ht zero hn⟩

variable {P}

theorem LocalLimit.end_decay (G : P.LocalLimit) (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) :
    ∃ C > (0:ℝ), ∃ d > (0:ℝ), ∃ r > (0:ℝ), ∀ x : SpatialPoint, r < ‖x‖ →
      |G.F (e.chart.symm x)| ≤ C * Real.exp (-(d*‖x‖)) := by
  obtain ⟨C,hC,d,hd,r,hr,L,bd⟩ := P.cut_decay e he
  refine ⟨C,hC,d,hd,r,hr,?_⟩
  intro x hx
  let p := e.chart.symm x
  apply le_of_tendsto (G.at_point p).1.abs
  filter_upwards [G.escape.eventually (eventually_ge_atTop L),G.inside (isCompact_singleton (x:=p))]
    with i hi hk
  have h := bd (G.u i) hi x hx
  rwa [Solution.zeroFirst,indicator_of_mem (interior_subset (hk (mem_singleton p)))] at h

end JSPPenrose.FixedProfileJet.ExhaustionData
