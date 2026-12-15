import JSPPenrose.ExhaustionNaturalGrowth
import JSPPenrose.ExhaustionBulkPoint

/-! Strong local convergence of the volume-weighted source on a smaller normal ball. -/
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

theorem LocalLimit.continuous_bulk (G : P.LocalLimit) : Continuous (P.bulk G.F G.Z) :=
  continuous_iff_continuousAt.mpr fun x =>
    P.bulk_continuousAt G.F G.Z (G.first_equation.1 x) (G.regular.2 x)

theorem LocalLimit.weighted_integral (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {r R : ℝ} (ht : closedBall (0:SpatialPoint) R ⊆ c.chart.target)
    (hf : JetConvergence (fun n => (G.u n).F ∘ c.chart.symm) (G.F ∘ c.chart.symm) R)
    (hz : JetConvergence (fun n => (G.u n).Z ∘ c.chart.symm) (G.Z ∘ c.chart.symm) R)
    (hr : r < R) (h : Tendsto (fun i => ∫ x in ball (0:SpatialPoint) r,
      error ((G.u i).F ∘ c.chart.symm) (G.F ∘ c.chart.symm) x) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x in ball (0:SpatialPoint) r,
      |c.weightedSource data (P.bulk (G.u i).F (G.u i).Z) x -
        c.weightedSource data (P.bulk G.F G.Z) x|) atTop (𝓝 0) := by
  let K := closedBall (0:SpatialPoint) r
  have hc : IsCompact K := isCompact_closedBall _ _
  have sub : K ⊆ c.chart.target := (closedBall_subset_closedBall hr.le).trans ht
  have symm := c.chart.continuousOn_symm.mono sub
  obtain ⟨W,hw,L,bd⟩ := P.bulk_chart_growth c hc sub
  have vol := (c.volumeDensity_continuousOn data).mono sub
  obtain ⟨reg,reg'⟩ := G.all_chart_equations c hc sub
  refine integral_of_quadratic_growth (f := fun i => (G.u i).F ∘ c.chart.symm)
    (g := G.F ∘ c.chart.symm)
    (u := fun i => c.weightedSource data (P.bulk (G.u i).F (G.u i).Z))
    (v := c.weightedSource data (P.bulk G.F G.Z)) hw (fun x hx => (reg x hx).1)
    (vol.mul (G.continuous_bulk.comp_continuousOn symm)) ?_ h ?_
  · filter_upwards [reg',G.inside (hc.image_of_continuousOn symm),
      G.escape.eventually (eventually_ge_atTop L)] with i hi hh hL
    have cts := (P.bulk_continuous (G.u i)).comp symm
      (fun _ hx => hh (mem_image_of_mem _ hx))
    exact ⟨vol.mul cts,fun x hx => ⟨(hi x hx).1,bd _ hL x hx⟩⟩
  exact fun s hs x hx hd => G.weighted_point_limit c hf hz (sub (ball_subset_closedBall hx))
    (ball_subset_ball hr.le hx) hs hd

end JSPPenrose.FixedProfileJet.ExhaustionData
