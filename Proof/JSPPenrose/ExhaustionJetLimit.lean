import JSPPenrose.ExhaustionJetCompactness

/-! Local first jets of the actual coupled solutions converge to the first jets of the limiting fields. -/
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


structure JetConvergence (f : ℕ → SpatialPoint → ℝ) (g : SpatialPoint → ℝ) (R : ℝ) : Prop where
  regular : ContDiffOn ℝ 1 g (ball 0 R)
  continuous_limit : TendstoUniformlyOn f g atTop (ball 0 R)
  derivative : TendstoUniformlyOn (fun n => fderiv ℝ (f n)) (fderiv ℝ g) atTop (ball 0 R)
  modulus : ∃ α > (0:ℝ), α < 1 ∧ ∃ H ≥ (0:ℝ),
    (∀ x ∈ ball (0:SpatialPoint) R, ∀ y ∈ ball (0:SpatialPoint) R,
      ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ H*dist x y^α) ∧
    ∃ B ≥ (0:ℝ), ∀ᶠ n in atTop, ChartJetBound (f n) R B H α

theorem jet_of_bounds {f : ℕ → SpatialPoint → ℝ} {g : SpatialPoint → ℝ}
    {R B H α : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hH : 0 ≤ H) (hα : 0 < α) (hα1 : α < 1)
    (pt : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 (g y)))
    (unif : TendstoUniformlyOn f g atTop (ball 0 R))
    (bd : ∀ᶠ n in atTop, ChartJetBound (f n) R B H α) : JetConvergence f g R := by
  obtain ⟨reg,df⟩ := derivative_limit hR hB hα pt bd
  refine ⟨reg,unif,df,α,hα,hα1,H,hH,?_,B,hB,bd⟩
  intro x hx y hy
  exact le_of_tendsto (((df.tendsto_at hx).sub (df.tendsto_at hy)).norm)
    (bd.mono (fun _ h => h.holder x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)))

variable {P}

theorem LocalLimit.normal_jets (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    (h0 : (0:SpatialPoint) ∈ c.chart.target) (hg : c.metricInCoordinates data 0 = 1) :
    ∃ r > (0:ℝ), closedBall (0:SpatialPoint) r ⊆ c.chart.target ∧
      JetConvergence (fun n => (G.u n).F ∘ c.chart.symm) (G.F ∘ c.chart.symm) r ∧
      JetConvergence (fun n => (G.u n).Z ∘ c.chart.symm) (G.Z ∘ c.chart.symm) r := by
  obtain ⟨r,hr,ht,α,hα,hα1,H,hH,C,hC,L,modulus⟩ := P.normal_gradient_holder c h0 hg
  obtain ⟨B,hB,D,bd⟩ := P.uniform_chart c (isCompact_closedBall _ _) ht
  have h := G.uniform ((isCompact_closedBall (0:SpatialPoint) r).image_of_continuousOn
    (c.chart.continuousOn_symm.mono ht))
  have ev := G.escape.eventually (eventually_ge_atTop (max L D))
  refine ⟨r,hr,ht,jet_of_bounds hr hB.le hH hα hα1 (fun y => (G.at_point _).1) ?_ ?_,
    jet_of_bounds hr hB.le hC (by norm_num : (0:ℝ)<1/4) (by norm_num) (fun y => (G.at_point _).2) ?_ ?_⟩
  · refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε he] with n hn
    intro y hy
    have d := hn _ (mem_image_of_mem _ (ball_subset_closedBall hy))
    rw [Prod.dist_eq] at d
    exact (max_lt_iff.mp d).1
  · filter_upwards [ev] with n hn
    have t := bd (G.u n) ((le_max_right _ _).trans hn)
    exact ⟨fun y hy => (t y hy).2.1.of_le (by norm_num),
      fun y hy => (t y hy).2.2.2.1,fun y hy => (t y hy).2.2.2.2.2.1,
      fun x hx y hy => (modulus _ ((le_max_left _ _).trans hn) x hx y hy).1⟩
  · refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε he] with n hn
    intro y hy
    have d := hn _ (mem_image_of_mem _ (ball_subset_closedBall hy))
    rw [Prod.dist_eq] at d
    exact (max_lt_iff.mp d).2
  filter_upwards [ev] with n hn
  have t := bd (G.u n) ((le_max_right _ _).trans hn)
  exact ⟨fun y hy => (t y hy).2.2.1,fun y hy => (t y hy).2.2.2.2.1,
    fun y hy => (t y hy).2.2.2.2.2.2,
    fun x hx y hy => (modulus _ ((le_max_left _ _).trans hn) x hx y hy).2⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
