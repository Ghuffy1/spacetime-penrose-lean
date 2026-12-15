import CompactChartMass
import TwoEndActiveMass
import WeightedBallTransfer
import PhysicalBallGain

/-! An active-stage scalar ceiling on an interior chart of the prepared
two-ended manifold, directly from the two variational equations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open MeasureTheory Metric Set Filter Manifold OuterAtlas ManifoldMixedGraph SmoothCoordinateChart CoupledWarp ClosedFloorEstimates
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance chartCeilMeas : MeasurableSpace M := borel M
local instance chartCeilBorel : BorelSpace M := ⟨rfl⟩

set_option maxHeartbeats 900000 in
/-- The bound precedes both truncation radii and all individual solutions.
The chart normalization and the source floor refer only to the prepared
background. The initial mass is deduced from the equations. -/
theorem two_end_active_chart_ceiling (data : SmoothInitialData M) (core : Set M) (hc : IsCompact core)
    (support : ∀ q∉core, data.secondFundamentalForm q=0) (a b : SmoothCoordinateChart M)
    (compact : ∀ R T : ℝ, IsCompact (twoEndTruncation a b R T))
    (hint : ∀ q : M, (𝓡∂ 3).IsInteriorPoint q) (n δ τ ε size m : ℝ) (hn : 0<n)
    (hδ : 0<δ) (hτ : 0<τ) (hsize : 0≤size) (hm : 0<m) (penalty : ℝ → ℝ)
    (hp : Continuous penalty) (pr : ∀ t, penalty t∈Icc (0:ℝ) 1) (off : ∀ t, 1≤t → penalty t=0)
    (c : SmoothCoordinateChart M) (x : SpatialPoint) (r : ℝ) (hr : 0<r) (U : Set SpatialPoint)
    (ho : IsOpen U) (ht : U⊆c.chart.target) (inside : closedBall x (2*r)⊆U)
    (normed : ∀ y∈closedBall x (2*r), c.volumeDensity data y∈Icc (1/2:ℝ) 2 ∧
      ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖≤1/2) :
    ∃ B : ℝ, ∀ (R T s : ℝ), s∈Icc (0:ℝ) 1 → ∀ F Z ρ P₀ P₁ : M → ℝ,
      Continuous ρ → Continuous P₀ → Continuous P₁ →
      (∀ y∈closedBall x (2*r), m≤ρ (c.chart.symm y)) →
      let D := twoEndTruncation a b R T
      MapsTo c.chart.symm U (interior D) →
      let p := reflectedDirichletInput F Z n s δ τ ε size hn ρ P₀ P₁ penalty
      RegularVariationalCut (ProfileHomotopy.dataAt data s) p D →
      let H := truncationHeight data D F Z n hn
      (∀ q∈D, -ε≤H q ∧ 0≤ρ q ∧ P₀ q∈Icc (0:ℝ) 1 ∧ P₁ q∈Icc (0:ℝ) 1) →
      ∀ y∈ball x r, Z (c.chart.symm y)≤B := by
  obtain ⟨A,hA,L,hL,initial⟩ := two_end_C1_starting_mass data core hc support a b compact hint n δ τ ε size m
    hn hδ hτ hsize hm penalty hp pr off
  let K := closedBall x (2*r)
  let patch := c.chart.symm '' K
  have comp : IsCompact K := isCompact_closedBall _ _
  have target : K⊆c.chart.target := inside.trans ht
  have cpatch : IsCompact patch := comp.image_of_continuousOn (c.chart.continuousOn_symm.mono target)
  let mass := 2*(A*(data.volume patch).toReal+L)
  have massPos : 0≤mass := by dsimp [mass]; positivity
  obtain ⟨C,hC,gain⟩ := active_ball_moment_gain data core hc support n δ τ ε size mass hn hδ hτ hsize massPos
    penalty hp (fun t => (pr t).2)
  let j₀ := max 1 (5*(n+2)^2/δ)
  obtain ⟨B,iteration⟩ := local_ceiling_from_graph_moments r j₀ C mass hr (le_max_left _ _) hC.le
  refine ⟨B,?_⟩
  intro R T s path F Z ρ P₀ P₁ hρ h₀ h₁ positive D hD p sol H geom
  let z := Z ∘ c.chart.symm
  let t := c.profileHeightInChart data n hn z (F ∘ c.chart.symm)
  let X := fun y => Real.exp (4*(z y-t y))
  have fc : ContDiffOn ℝ 2 (F ∘ c.chart.symm) U := fun y hy =>
    (c.scalar_contDiffAt_of_contMDiffAt_two F (ht hy)
      ((sol.first_regular _ (interior_subset (hD hy))).contMDiffAt (mem_interior_iff_mem_nhds.mp (hD hy)))).contDiffWithinAt
  have zc : ContDiffOn ℝ 1 z U := fun y hy =>
    (c.scalar_contDiffAt_of_contMDiffAt_one Z (ht hy)
      ((sol.second_regular _ (interior_subset (hD hy))).contMDiffAt (mem_interior_iff_mem_nhds.mp (hD hy)))).contDiffWithinAt
  have tc := (c.profileHeightInChart_contDiffOn data n hn ho ht zc fc).continuousOn
  have xc : ContinuousOn X K := (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (zc.continuousOn.sub tc))).mono inside
  let root := fun q => Real.exp (4*(Z q-H q))
  let density := fun q => root q^2+root q*Real.exp (2*Z q)
  have hpatch : patch⊆interior D := by rintro _ ⟨y,hy,rfl⟩; exact hD (inside hy)
  have floor : ∀ q∈patch, m≤ρ q := by rintro _ ⟨y,hy,rfl⟩; exact positive _ hy
  have physical := (initial R T s path F Z ρ P₀ P₁ sol hρ h₀ h₁ geom patch cpatch hpatch floor).2
  have matchF (y : SpatialPoint) (hy : y∈K) : density (c.chart.symm y)=X y^2+X y*Real.exp (2*z y) := by
    have h := hD (inside hy)
    have f := ((sol.first_regular _ (interior_subset h)).contMDiffAt (mem_interior_iff_mem_nhds.mp h)).mdifferentiableAt (by norm_num)
    have eqH : t y=H (c.chart.symm y) := by
      rw [show H (c.chart.symm y)=_ from truncationHeight_eq_interior data D F Z n hn h]
      exact c.profileHeightInChart_eq_intrinsic_height data n hn Z F (target hy) f
    change Real.exp (4*(z y-H (c.chart.symm y)))^2+Real.exp (4*(z y-H (c.chart.symm y)))*Real.exp (2*z y)=_
    simp only [X,eqH]
  obtain ⟨square,first⟩ := compact_chart_starting_integrals c data (fun q _ => hint q) K comp target X z density
    xc (zc.continuousOn.mono inside) (fun _ _ => (Real.exp_pos _).le) (fun y hy => (normed y hy).1.1) matchF _ physical
  apply iteration x z X xc (fun y hy => chart_graph_root_at_least_one c data n hn z (F ∘ c.chart.symm) y (target hy))
    (zc.continuousOn.mono inside) first
  intro k hk u v hu gap hv
  have outer : closedBall x v⊆K := closedBall_subset_closedBall hv
  have small : (∫ y in closedBall x v, X y^2)≤mass :=
    (setIntegral_mono_set ((xc.pow 2).integrableOn_compact comp) (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hy => outer hy)).trans square
  exact gain s k path ((le_max_left _ _).trans hk) ((div_le_iff₀ hδ).mp ((le_max_right _ _).trans hk))
    D F Z ρ P₀ P₁ hρ h₀ h₁ (fun q hq => (geom q hq).2) sol c U (fun q _ => hint q) ho ht hD x u v
    (hr.le.trans hu) gap (outer.trans inside) (fun y hy => normed y (outer (ball_subset_closedBall hy))) small

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.two_end_active_chart_ceiling
