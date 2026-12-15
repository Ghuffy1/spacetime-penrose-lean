import BallPowerGain

/-! Section 4.2's power gain for the active physical variational solution. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Metric Filter MeasureTheory Manifold CoupledWarp SmoothCoordinateChart ManifoldMixedGraph ClosedFloorEstimates
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
theorem chart_graph_root_at_least_one (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (n : ℝ) (hn : 0<n)
    (z f : SpatialPoint → ℝ) (y : SpatialPoint) (hy : y∈c.chart.target) :
    1≤Real.exp (4*(z y-c.profileHeightInChart data n hn z f y)) := by
  have slope := c.profileSlopeSquareInChart_nonneg data f hy
  have root := profileRootDenominator_eq_exp slope (c.profileHeightInChart_equation data n hn z f hy)
  rw [←root]
  exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) slope)))

set_option maxHeartbeats 600000 in
/-- The original two equations give the local power gain, with only the
squared graph-root mass of (15) required on the outer ball. -/
theorem active_ball_moment_gain (data : SmoothInitialData M) (core : Set M) (hcore : IsCompact core)
    (support : ∀ q∉core, data.secondFundamentalForm q=0)
    (n δ τ ε size mass : ℝ) (hn : 0<n) (hδ : 0<δ) (hτ : 0<τ) (hsize : 0≤size) (hM : 0≤mass)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) (hrange : ∀ v, penalty v≤1) :
    ∃ C>(0:ℝ), ∀ (s k : ℝ), s∈Icc (0:ℝ) 1 → 1≤k → 5*(n+2)^2≤k*δ →
      ∀ (D : Set M) (F Z ρ P₀ P₁ : M → ℝ), Continuous ρ → Continuous P₀ → Continuous P₁ →
      (∀ q∈D, 0≤ρ q ∧ P₀ q∈Icc (0:ℝ) 1 ∧ P₁ q∈Icc (0:ℝ) 1) →
      let p := reflectedDirichletInput F Z n s δ τ ε size hn ρ P₀ P₁ penalty
      RegularVariationalCut (ProfileHomotopy.dataAt data s) p D →
      ∀ (c : SmoothCoordinateChart M) (U : Set SpatialPoint), c.chart.source⊆(𝓡∂ 3).interior M → IsOpen U →
      U⊆c.chart.target → MapsTo c.chart.symm U (interior D) → ∀ (x : SpatialPoint) (u v : ℝ), 0≤u → u<v → closedBall x v⊆U →
      (∀ y∈ball x v, c.volumeDensity data y∈Icc (1/2:ℝ) 2 ∧ ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖≤1/2) →
      let z := Z ∘ c.chart.symm
      let t := c.profileHeightInChart data n hn z (F ∘ c.chart.symm)
      let X := fun y => Real.exp (4*(z y-t y))
      (∫ y in closedBall x v, (X y)^2)≤mass →
      (∫ y in ball x u, X y*Real.exp ((11/5:ℝ)*k*z y))^(10/11:ℝ) ≤
        C*k^2*(1+((v-u)⁻¹)^2)*(∫ y in ball x v, X y*Real.exp (2*k*z y)) := by
  obtain ⟨A,hA,cacc⟩ := active_ball_power_energy data core hcore support n δ τ ε size hn hδ hτ hsize penalty hp hrange
  obtain ⟨C,hC,gain⟩ := ball_sobolev_power_gain A mass hA.le hM
  refine ⟨C,hC,?_⟩
  intro s k path hk large D F Z ρ P₀ P₁ hρ h₀ h₁ weights p sol c U hint ho hu hD x u v upos gap contained normed z t X massBound
  let K := closedBall x v
  have fC : ContDiffOn ℝ 2 (F ∘ c.chart.symm) U := fun y hy =>
    (c.scalar_contDiffAt_of_contMDiffAt_two F (hu hy)
      ((sol.first_regular _ (interior_subset (hD hy))).contMDiffAt (mem_interior_iff_mem_nhds.mp (hD hy)))).contDiffWithinAt
  have zC : ContDiffOn ℝ 1 z U := fun y hy =>
    (c.scalar_contDiffAt_of_contMDiffAt_one Z (hu hy)
      ((sol.second_regular _ (interior_subset (hD hy))).contMDiffAt (mem_interior_iff_mem_nhds.mp (hD hy)))).contDiffWithinAt
  have tC := (c.profileHeightInChart_contDiffOn data n hn ho hu zC fC).continuousOn
  have xc : ContinuousOn X U := Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (zC.continuousOn.sub tC))
  obtain ⟨w,wC,pos,matchX⟩ := extend_positive_ball_weight K isClosed_closedBall X (xc.mono contained) (fun _ _ => Real.exp_pos _)
  have useK : ball x v⊆K := ball_subset_closedBall
  have wu : (∫ y in closedBall x v, (w y)^2)≤mass := (setIntegral_congr_fun isClosed_closedBall.measurableSet
    fun y hy => congrArg (·^2) (matchX hy)).trans_le massBound
  have bound := gain x u v k upos gap hk U ho contained z w zC wC pos (fun y hy => (matchX hy).symm ▸
    chart_graph_root_at_least_one c data n hn z (F ∘ c.chart.symm) y (hu (contained hy))) wu (by
    intro η hη comp supp
    obtain ⟨il,ir,est⟩ := cacc s k path hk large D F Z ρ P₀ P₁ hρ h₀ h₁ weights sol c U hint ho hu hD x v contained normed η hη comp supp
    have e : ballPowerEnergy k z X η=ᵐ[volume.restrict (ball x v)] ballPowerEnergy k z w η :=
      (ae_restrict_mem measurableSet_ball).mono fun y hy => by simp only [ballPowerEnergy,matchX (useK hy)]
    have f : ballPowerError k z X η=ᵐ[volume.restrict (ball x v)] ballPowerError k z w η :=
      (ae_restrict_mem measurableSet_ball).mono fun y hy => by simp only [ballPowerError,matchX (useK hy)]
    change (∫ y in ball x v, ballPowerEnergy k z X η y)≤A*(∫ y in ball x v, ballPowerError k z X η y) at est
    exact ⟨il.congr e,ir.congr f,by rwa [←integral_congr_ae e,←integral_congr_ae f]⟩)
  have id (a t : ℝ) (sub : ball x a⊆K) : (∫ y in ball x a, w y*Real.exp (t*z y))=∫ y in ball x a, X y*Real.exp (t*z y) :=
    setIntegral_congr_fun measurableSet_ball fun y hy => congrArg (·*Real.exp (t*z y)) (matchX (sub hy))
  rwa [id u ((11/5)*k) ((ball_subset_ball gap.le).trans useK),id v (2*k) useK] at bound

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.active_ball_moment_gain
