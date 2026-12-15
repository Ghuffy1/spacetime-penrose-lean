import JSPPenrose.ExhaustionFirstHigher
import JSPPenrose.ExhaustionHigherLoad

/-! A coupled interior bootstrap on the complete prepared double. Each step uses the gained derivative of the first field to control the source in the second equation. -/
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


variable {P} {n : ℕ}

theorem LocalLimit.second_higher (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) (h0 : (0:SpatialPoint) ∈ c.chart.target)
    (af : HigherHolder (n+3) (G.F ∘ c.chart.symm))
    (az : HigherHolder (n+2) (G.Z ∘ c.chart.symm)) :
    HigherHolder (n+3) (G.Z ∘ c.chart.symm) := by
  let f := G.F ∘ c.chart.symm
  let z := G.Z ∘ c.chart.symm
  obtain ⟨ha,hb⟩ := P.second_fields_higher c f z h0 af.fderiv_scalar az
  have pos := eventually_of_mem (c.chart.open_target.mem_nhds h0)
    (fun y hy => P.secondMatrix_positive c f z hy)
  refine CenterTests.gain ?_ ha hb az (G.bulk_higher c hp h0 af az) pos
  refine ⟨_,c.chart.open_target.mem_nhds h0,?_⟩
  intro r _ sub φ hφ
  have test := G.second_equation c (fun p _ => P.geom.interior p) (ball 0 r)
    isOpen_ball (ball_subset_closedBall.trans sub) (fun y _ =>
      ⟨by simp,P.geom.interior _⟩) φ hφ.1 hφ.2.1 hφ.2.2
  refine Eq.trans (Finset.sum_congr rfl ?_) test
  intro k _
  apply setIntegral_congr_fun isOpen_ball.measurableSet
  intro y hy
  exact congrArg (fun v => v * partialDerivative k φ y)
    (P.second_linear_flux c G.F G.Z k (sub (ball_subset_closedBall hy))).symm

theorem LocalLimit.higher (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (h0 : (0:SpatialPoint) ∈ c.chart.target) (hmetric : c.metricInCoordinates data 0 = 1) (k : ℕ) :
    HigherHolder (k+2) (G.F ∘ c.chart.symm) ∧ HigherHolder (k+2) (G.Z ∘ c.chart.symm) := by
  induction k with
  | zero =>
    obtain ⟨R,hR,ht,hf,hz⟩ := G.normal_jets c h0 hmetric
    exact ⟨higherHolder_two (c.scalar_contDiffAt_of_contMDiffAt_two G.F h0 (G.first_equation.1 _))
      (G.first_holder c hR ht hf hz),
      higherHolder_two (c.scalar_contDiffAt_of_contMDiffAt_two G.Z h0 (G.second_C2 hp _))
      (G.second_holder c hp hR ht hf hz)⟩
  | succ k ih =>
    have h := G.first_higher c h0 hmetric ih.1 ih.2
    exact ⟨h, G.second_higher c hp h0 h ih.2⟩

theorem LocalLimit.smooth (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) (⊤:ℕ∞) G.F ∧ ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) (⊤:ℕ∞) G.Z := by
  suffices h : ∀ f ∈ ({G.F,G.Z} : Set (M → ℝ)), ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) (⊤:ℕ∞) f from
    ⟨h _ (by simp),h _ (by simp)⟩
  intro f hf p
  obtain ⟨c,_,h0,_,src,zero,hg,_⟩ := exists_slope_aligned_normal_chart data
    (fun _ : M => (0:ℝ)) p (P.geom.interior p) mdifferentiableAt_const
  have h : ContDiffAt ℝ (⊤:ℕ∞) (f ∘ c.chart.symm) (c.chart p) := by
    rw [zero,contDiffAt_infty]
    intro k
    obtain ⟨a,b⟩ := G.higher c hp h0 hg k
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl
    · exact a.lower.lower.regular
    · exact b.lower.lower.regular
  have chart := c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds src)
  apply (h.contMDiffAt.comp p chart).congr_of_eventuallyEq
  filter_upwards [c.chart.open_source.mem_nhds src] with x hx
  simp only [Function.comp_apply,c.chart.left_inv hx]

end JSPPenrose.FixedProfileJet.ExhaustionData
