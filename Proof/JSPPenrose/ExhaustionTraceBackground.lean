import JSPPenrose.ExhaustionSelection
import JSPPenrose.PhysicalC1InteriorQuarter

/-! Trace bounds on any compact coordinate patch, with constants independent of both the radius and the choice of solution. -/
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


omit [T2Space M] in
theorem uniform_weight_bounds (x : M) :
    |P.ρ x| ≤ max P.κ 1 ∧ |P.weight 4 x| ≤ max P.κ 1 ∧
      |P.weight (2*P.β) x| ≤ max P.κ 1 := by
  obtain ⟨h,h₀,h₁⟩ := P.weights.2.2.2 x
  rw [abs_of_pos h,abs_of_nonneg h₀.1,abs_of_nonneg h₁.1]
  exact ⟨(mul_le_of_le_one_right P.hκ.le h₀.2).trans (le_max_left _ _),
    h₀.2.trans (le_max_right _ _),h₁.2.trans (le_max_right _ _)⟩

theorem uniform_trace_background (c : SmoothCoordinateChart M) {K : Set SpatialPoint}
    (hc : IsCompact K) (hne : K.Nonempty) (ht : K ⊆ c.chart.target) :
    ∃ B > (0:ℝ), ∃ ν > (0:ℝ), ∃ A L : ℝ, ∀ u : P.Solution, L ≤ u.r →
      (∀ y ∈ K, c.chart.symm y ∈ interior (P.cut u.r) ∩ (𝓡∂ 3).interior M) ∧
      (∀ y ∈ K, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 u.F (c.chart.symm y)) ∧
      ContDiffOn ℝ 1 (u.Z ∘ c.chart.symm) K ∧
      (∀ y ∈ K, ∀ e, ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖ ≤ e →
        interiorTraceBoundsAt c data P.n (-P.ε) A B B ν B B e P.τ P.positive
          (u.Z ∘ c.chart.symm) (u.F ∘ c.chart.symm) y) := by
  obtain ⟨A,_,a,high⟩ := P.ceiling
  obtain ⟨C,_,cap⟩ := P.cap_bound
  obtain ⟨r,inside⟩ := (P.covers_compact
    (hc.image_of_continuousOn (c.chart.continuousOn_symm.mono ht))).exists
  obtain ⟨B,hB,hcap,ν,hν,bg⟩ := compact_trace_background c data hc hne ht C
  refine ⟨B,zero_lt_one.trans_le hB,ν,hν,A,max r a,?_⟩
  intro u hu
  have pair := P.trace_pair_on u (Subset.refl _) (high u ((le_max_right _ _).trans hu)) (cap u)
  have hD (y) (hy : y ∈ K) : c.chart.symm y ∈ interior (P.cut u.r) ∩ (𝓡∂ 3).interior M :=
    ⟨interior_mono (P.cuts_grow ((le_max_left _ _).trans hu))
      (inside (mem_image_of_mem _ hy)),P.geom.interior _⟩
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
