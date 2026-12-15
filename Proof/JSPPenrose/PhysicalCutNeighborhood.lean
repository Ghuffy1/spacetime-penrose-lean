import JSPPenrose.PreparedFlux

/-! Local bounds at every interior point of each unbounded-radius family member. The radius and constants here may depend on the cut. -/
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

theorem Solution.first_two (u : P.Solution) {p : M} (h : p ∈ interior (P.cut u.r)) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 u.F p :=
  u.equations.first_regular.contMDiffAt (mem_interior_iff_mem_nhds.mp h)

theorem Solution.second_one (u : P.Solution) {p : M} (h : p ∈ interior (P.cut u.r)) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 u.Z p :=
  u.equations.second_regular.contMDiffAt (mem_interior_iff_mem_nhds.mp h)

theorem Solution.chart_neighborhood (u : P.Solution) (c : SmoothCoordinateChart M)
    {y : SpatialPoint} (hy : y ∈ c.chart.target) (hs : c.chart.symm y ∈ interior (P.cut u.r)) :
    c.chart.target ∩ c.chart.symm ⁻¹' interior (P.cut u.r) ∈ 𝓝 y :=
  inter_mem (c.chart.open_target.mem_nhds hy)
    ((c.chart.continuousAt_symm hy).preimage_mem_nhds (isOpen_interior.mem_nhds hs))


theorem Solution.background (u : P.Solution) (c : SmoothCoordinateChart M)
    {K : Set SpatialPoint} (hc : IsCompact K) (hne : K.Nonempty) (ht : K ⊆ c.chart.target)
    (hi : MapsTo c.chart.symm K (interior (P.cut u.r))) :
    ∃ B > (0:ℝ), ∃ ν > (0:ℝ), ∃ A : ℝ,
      (∀ y ∈ K, c.chart.symm y ∈ interior (P.cut u.r) ∩ (𝓡∂ 3).interior M) ∧
      (∀ y ∈ K, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 u.F (c.chart.symm y)) ∧
      ContDiffOn ℝ 1 (u.Z ∘ c.chart.symm) K ∧
      (∀ y ∈ K, ∀ e, ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖ ≤ e →
        interiorTraceBoundsAt c data P.n (-P.ε) A B B ν B B e P.τ P.positive
          (u.Z ∘ c.chart.symm) (u.F ∘ c.chart.symm) y) := by
  obtain ⟨A,high⟩ := (P.cut_compact u.r).exists_bound_of_continuousOn
    (show ContinuousOn u.Z (P.cut u.r) from u.equations.second_regular.continuousOn)
  obtain ⟨C,_,cap⟩ := P.cap_bound
  obtain ⟨B,hB,hcap,ν,hν,bg⟩ := compact_trace_background c data hc hne ht C
  refine ⟨B,zero_lt_one.trans_le hB,ν,hν,A,?_⟩
  have pair := P.trace_pair_on u (Subset.refl _) (fun p hp =>
    (le_abs_self _).trans (by simpa using high p hp)) (cap u)
  have hD (y) (hy : y ∈ K) : c.chart.symm y ∈ interior (P.cut u.r) ∩ (𝓡∂ 3).interior M :=
    ⟨hi hy,P.geom.interior _⟩
  have hf (y) (hy : y ∈ K) := pair.first_regular _ (hD y hy)
  refine ⟨hD,hf,fun y hy => (c.scalar_contDiffAt_of_contMDiffAt_one u.Z (ht hy)
    (pair.second_regular _ (hD y hy))).contDiffWithinAt,?_⟩
  intro y hy e he
  obtain ⟨g₁,g₂,vol,upper,hK,christ,ric,_⟩ := bg y hy
  have eq := c.profileHeightInChart_eq_intrinsic_height data P.n P.positive u.Z u.F
    (ht hy) ((hf y hy).mdifferentiableAt (by norm_num))
  exact ⟨he,g₁,g₂,vol,upper,eq.symm ▸ pair.height _ (hD y hy),pair.value _ (hD y hy),
    hK,(pair.capillarity _ (hD y hy)).trans hcap,christ,ric⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
