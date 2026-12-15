import JSPPenrose.ExhaustionFirstC2

/-! Evaluation at the center of a normal chart recovers the original first trace with its exact forcing. -/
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


variable {P}

theorem LocalLimit.trace_at_zero (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    (h0 : (0:SpatialPoint) ∈ c.chart.target) (hg : c.metricInCoordinates data 0 = 1) :
    let p := c.chart.symm 0
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 G.F p ∧
      CapillaryTrace.traceValue data G.Z G.F P.n P.positive p = P.τ * G.F p := by
  intro p
  obtain ⟨R,hR,ht,hf,hz⟩ := G.normal_jets c h0 hg
  obtain ⟨r,hr,hrR,C2⟩ := G.local_first_C2 c hR ht hf hz
  let f := G.F ∘ c.chart.symm
  let z := G.Z ∘ c.chart.symm
  let K := closedBall (0:SpatialPoint) r
  let U := ball (0:SpatialPoint) r
  have mem : c.chart p ∈ U := by
    rw [show c.chart p = 0 from c.chart.right_inv h0]
    exact mem_ball_self hr
  have src : p ∈ c.chart.source := c.chart.map_target h0
  have chart := (c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds src)).of_le
    (by norm_num : (2:ℕ∞ω) ≤ (⊤:ℕ∞))
  have reg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 G.F p := by
    apply (((C2.contDiffAt (isOpen_ball.mem_nhds mem)).contMDiffAt).comp p chart).congr_of_eventuallyEq
    filter_upwards [c.chart.open_source.mem_nhds src] with x hx
    simp only [Function.comp_apply,c.chart.left_inv hx]
  refine ⟨reg,?_⟩
  have sub : K ⊆ ball 0 R := closedBall_subset_ball hrR
  have hit : K ⊆ c.chart.target := (sub.trans ball_subset_closedBall).trans ht
  have hU : U ⊆ c.chart.target := ball_subset_closedBall.trans hit
  have cf (x) (hx : x ∈ K) : ContDiffAt ℝ 1 f x := hf.regular.contDiffAt (isOpen_ball.mem_nhds (sub hx))
  have cw (x) (hx : x ∈ K) : ContDiffAt ℝ 1 z x := hz.regular.contDiffAt (isOpen_ball.mem_nhds (sub hx))
  obtain ⟨v,hv,val,der⟩ := graph_of_C1_on_ball cf
  have test := P.graph_balance c hit cf cw (G.first_balance c hrR ht hf hz) v val der
  have eq : coordinateGradientMap U v = vectorOfClasses (fun i => v i.succ) := by
    apply Lp.ext
    exact (coordinateGradientMap_ae U v).trans (vectorOfClasses_ae (fun i => v i.succ)).symm
  have tr := trace_of_coordinate_weak_C2_with_C1 ⟨U,isOpen_ball⟩
    (c.metricInCoordinates data) (c.tensorInCoordinates data) z
    (fun y hy => (c.metricInCoordinates_contDiffAt data (hU hy)).contDiffWithinAt)
    (fun y hy => (c.tensorInCoordinates_contDiffAt data (hU hy)).contDiffWithinAt)
    (fun y hy => (cw y (ball_subset_closedBall hy)).contDiffWithinAt)
    (fun y hy => c.metricInCoordinates_posDef data (hU hy))
    (fun i j => funext fun y => c.metricInCoordinates_symmetric data y i j)
    P.n P.positive 0 P.τ v hv f C2 val.symm (by rw [← eq] at test; exact test)
  have e := tr.2 0 (mem_ball_self hr)
  rw [zero_mul,add_zero] at e
  rw [c.capillary_trace_eq_chart data G.Z G.F P.n P.positive h0 reg]
  exact e

theorem LocalLimit.first_equation (G : P.LocalLimit) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 G.F ∧
    ∀ x, intrinsicFirstTrace data G.F G.Z 1 P.n P.positive x = P.τ * G.F x := by
  have point (x : M) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 G.F x ∧
      CapillaryTrace.traceValue data G.Z G.F P.n P.positive x = P.τ * G.F x := by
    obtain ⟨c,_,h0,back,_,_,hg,_⟩ := exists_slope_aligned_normal_chart data
      (fun _ : M => (0:ℝ)) x (P.geom.interior x) mdifferentiableAt_const
    rw [← back]
    exact G.trace_at_zero c h0 hg
  refine ⟨fun x => (point x).1,?_⟩
  intro x
  simpa only [intrinsicFirstTrace,one_mul,CapillaryTrace.traceValue,CapillaryTrace.correction,
    CapillaryTrace.height,CapillaryTrace.slopeNormSq,CapillaryTrace.fluxWeight] using! (point x).2

end JSPPenrose.FixedProfileJet.ExhaustionData
