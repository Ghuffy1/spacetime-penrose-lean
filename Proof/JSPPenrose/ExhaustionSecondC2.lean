import JSPPenrose.ExhaustionLoadHolder
import JSPPenrose.SecondLinearFields
import JSPPenrose.LinearDriftTests
import JSPPenrose.ExhaustionSecondEquation

/-! Twice continuous differentiability of the limiting second field on the whole prepared double. -/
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

theorem LocalLimit.local_second_C2 (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (h0 : (0:SpatialPoint) ∈ c.chart.target) (hg : c.metricInCoordinates data 0 = 1) :
    ContDiffAt ℝ 2 (G.Z ∘ c.chart.symm) 0 := by
  obtain ⟨R,hR,ht,hf,hz⟩ := G.normal_jets c h0 hg
  let f := G.F ∘ c.chart.symm
  let z := G.Z ∘ c.chart.symm
  let A := P.secondMatrix c f z
  let b := P.secondDrift c f z
  let s := P.chartBulk c G.F G.Z
  have cf := c.scalar_contDiffAt_of_contMDiffAt_two G.F h0 (G.first_equation.1 _)
  have cz := c.scalar_contDiffAt_of_contMDiffAt_one G.Z h0 (G.regular.2 _)
  have gra := hz.holder_zero hR
  obtain ⟨ha,hb⟩ := P.second_fields_holder c f z h0
    (firstHolder_fderiv cf (G.first_holder c hR ht hf hz)) (firstHolder_scalar cz gra)
  have hs : HolderAtZero s := G.bulk_holder c hp hR ht hf hz
  have hd : HolderAtZero (fieldDiv b) := hb.divergence
  have he : ∀ᶠ x in 𝓝 0, PositiveFieldAt A x :=
    (c.chart.open_target.eventually_mem h0).mono (fun _ hx => P.secondMatrix_positive c f z hx)
  apply linear_holder_center ha cz gra (hd.sub hs) he
  obtain ⟨W,hW,_,_,hα,hw⟩ := hd
  let V := c.chart.target ∩ W ∩ {x | ContDiffAt ℝ 1 b x} ∩ {x | ContDiffAt ℝ 1 A x}
  have hv : V ∈ 𝓝 (0:SpatialPoint) := inter_mem
    (inter_mem (inter_mem (c.chart.open_target.mem_nhds h0) hW)
      (hb.regular.eventually (by simp))) (ha.regular.eventually (by simp))
  refine ⟨V,hv,?_⟩
  intro r _ sub
  let K := closedBall (0:SpatialPoint) r
  have target : K ⊆ c.chart.target := fun _ hx => (sub hx).1.1.1
  have cs : ContinuousOn s K :=
    (P.chartBulk_eq c target G.F G.Z (fun _ _ => G.first_equation.1 _) (fun _ _ => G.regular.2 _)).1
  have grad : ContinuousOn (_root_.gradient z) K :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn (fun x hx =>
      ((c.scalar_contDiffAt_of_contMDiffAt_one G.Z (target hx)
        (G.regular.2 _)).continuousAt_fderiv one_ne_zero).continuousWithinAt)
  refine remove_drift (fun _ hx => (sub hx).1.2)
    ((hw.continuousOn hα).mono (fun _ hx => (sub hx).1.1.2)) cs
    (fun x hx => (show ContDiffAt ℝ 1 A x from (sub hx).2).continuousAt.continuousWithinAt) grad ?_
  intro φ hφ
  have test := G.second_equation c (fun p _ => P.geom.interior p) (ball 0 r)
    isOpen_ball (ball_subset_closedBall.trans target) (fun y _ =>
      ⟨by simp,P.geom.interior _⟩) φ hφ.1 hφ.2.1 hφ.2.2
  refine Eq.trans (Finset.sum_congr rfl ?_) test
  intro k _
  apply setIntegral_congr_fun isOpen_ball.measurableSet
  intro y hy
  exact congrArg (fun v => v * partialDerivative k φ y)
    (P.second_linear_flux c G.F G.Z k (target (ball_subset_closedBall hy))).symm

theorem LocalLimit.second_C2 (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 G.Z := by
  intro p
  obtain ⟨c,_,h0,_,src,zero,hg,_⟩ := exists_slope_aligned_normal_chart data
    (fun _ : M => (0:ℝ)) p (P.geom.interior p) mdifferentiableAt_const
  have h : ContDiffAt ℝ 2 (G.Z ∘ c.chart.symm) (c.chart p) := by
    rw [zero]
    exact G.local_second_C2 c hp h0 hg
  have chart := (c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds src)).of_le
    (by norm_num : (2:ℕ∞ω) ≤ (⊤:ℕ∞))
  apply ((h.contMDiffAt).comp p chart).congr_of_eventuallyEq
  filter_upwards [c.chart.open_source.mem_nhds src] with x hx
  simp only [Function.comp_apply,c.chart.left_inv hx]

end JSPPenrose.FixedProfileJet.ExhaustionData
