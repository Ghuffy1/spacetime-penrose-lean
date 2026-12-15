import JSPPenrose.ExhaustionJointJets
import JSPPenrose.ExhaustionChartEquation

/-! Strong local convergence of all coordinate Hessian entries along the actual exhaustion. -/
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


attribute [local instance] indexTopology indexOrder
open CompactFlatHessian CoupledWarp

variable {P}

theorem LocalLimit.hessian_chart (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    (h0 : (0:SpatialPoint) ∈ c.chart.target) (hg : c.metricInCoordinates data 0 = 1) :
    ∃ R > (0:ℝ), closedBall (0:SpatialPoint) R ⊆ c.chart.target ∧
      JetConvergence (fun n => (G.u n).F ∘ c.chart.symm) (G.F ∘ c.chart.symm) R ∧
      JetConvergence (fun n => (G.u n).Z ∘ c.chart.symm) (G.Z ∘ c.chart.symm) R ∧
      ∃ r > (0:ℝ), r < R ∧
        Tendsto (fun i => ∫ x in ball (0:SpatialPoint) r,
          weakHessianSquare (fun k l y => classicalSecond ((G.u i).F ∘ c.chart.symm) k l y -
            classicalSecond (G.F ∘ c.chart.symm) k l y) x) atTop (𝓝 0) := by
  obtain ⟨R,hR,ht,hf,hz⟩ := G.normal_jets c h0 hg
  let t := R/2
  let K := closedBall (0:SpatialPoint) t
  have lt : t < R := half_lt_self hR
  have sub : K ⊆ ball 0 R := closedBall_subset_ball lt
  have hit : K ⊆ c.chart.target := (sub.trans ball_subset_closedBall).trans ht
  obtain ⟨top,ev⟩ := G.all_chart_equations c (isCompact_closedBall _ _) hit
  obtain ⟨N,hN⟩ := eventually_atTop.mp ev
  let u := tailField N (fun i => (G.u i).F ∘ c.chart.symm) (G.F ∘ c.chart.symm)
  let v := tailField N (fun i => (G.u i).Z ∘ c.chart.symm) (G.Z ∘ c.chart.symm)
  have eq (i : ℕ∞) (x : SpatialPoint) (hx : x ∈ K) : P.ChartEquation c (u i) (v i) x := by
    induction i using ENat.recTopCoe with
    | top => simpa only [u,v,tail_top] using top x hx
    | coe n => simpa only [u,v,tail_nat] using hN (n+N) (Nat.le_add_left N n) x hx
  have reg (i) (x) (hx : x ∈ K) := (eq i x hx).1
  obtain ⟨val,grad⟩ := hf.joint sub N (fun i x hx => (reg i x hx).of_le (by norm_num))
  have zval := (hz.joint sub N (fun i x hx => (eq i x hx).2.1)).1
  have tensor (k l : SpatialIndex) : ContinuousOn (fun z : ℕ∞ × SpatialPoint =>
      c.tensorInCoordinates data z.2 k l) (univ ×ˢ K) := by
    have h : ContinuousOn (c.tensorInCoordinates data) K := fun x hx =>
      (c.tensorInCoordinates_contDiffAt data (hit hx)).continuousAt.continuousWithinAt
    exact (continuousOn_pi.mp (continuousOn_pi.mp h k) l).comp continuous_snd.continuousOn
      (fun _ hx => hx.2)
  let a (i : ℕ∞) := capillaryPrincipal P.n P.positive (c.metricInCoordinates data) (v i) (u i)
  have joint := joint_capillary_data P.n P.positive P.τ K (c.metricInCoordinates data)
    (fun _ : ℕ∞ => c.tensorInCoordinates data) v u
    (fun _ hx => c.metricInCoordinates_contDiffAt data (hit hx))
    (fun _ hx => c.metricInCoordinates_posDef data (hit hx)) tensor zval val grad
    (fun i x hx => (eq i x hx).2.2)
  obtain ⟨r,hr,hrt,lim⟩ := local_cordes_continuity (⊤:ℕ∞) 0 t (half_pos hR) u a reg val
    (fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn grad) joint.1 joint.2
    (capillary_defect_at_center P.n P.positive _ _ _ 0 hg)
  refine ⟨R,hR,ht,hf,hz,r,hr,hrt.trans lt,(tendsto_add_atTop_iff_nat N).mp ?_⟩
  simpa only [Function.comp_def,u,tail_top,tail_nat] using lim.comp index_tendsto

end JSPPenrose.FixedProfileJet.ExhaustionData
