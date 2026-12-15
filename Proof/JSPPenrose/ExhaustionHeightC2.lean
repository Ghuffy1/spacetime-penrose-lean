import JSPPenrose.HeightStateSmooth

/-! Coordinate formula and twice continuous differentiability of the implicit log conformal factor. -/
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


def hChart (c : SmoothCoordinateChart M) (F Z : M → ℝ) :=
  (P.height F Z) ∘ c.chart.symm

def lapse (c : SmoothCoordinateChart M) (F Z : M → ℝ) :=
  profileLapse P.n ∘ P.hChart c F Z

omit [T2Space M] in
theorem height_eq_state (c : SmoothCoordinateChart M) (F Z : M → ℝ)
    {y : SpatialPoint} (hy : y ∈ c.chart.target)
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) F (c.chart.symm y)) :
    P.hChart c F Z y =
      stateHeight c data P.n P.positive (fieldFluxState (F ∘ c.chart.symm) (Z ∘ c.chart.symm) y) := by
  have hnorm := c.gradientNorm_sq_eq_coordinate_inner_at data F hy hf
  have eq : stateSquare c data (fieldFluxState (F ∘ c.chart.symm) (Z ∘ c.chart.symm) y) =
      data.tangentNorm (c.chart.symm y) (data.gradient F (c.chart.symm y)) ^ 2 := by
    rw [hnorm]
    exact real_inner_comm _ _
  unfold stateHeight
  rw [eq,Real.sqrt_sq (data.tangentNorm_nonneg _ _)]
  rfl

variable {P}

theorem LocalLimit.C3_chart (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    ContDiffAt ℝ 3 (G.F ∘ c.chart.symm) y := by
  have inv := (c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hy)).of_le
    (by norm_num : (3:ℕ∞ω) ≤ (⊤:ℕ∞))
  exact ((G.first_C3 hp _).comp y inv).contDiffAt

theorem LocalLimit.height_C2 (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    ContDiffAt ℝ 2 (P.hChart c G.F G.Z) y := by
  let q := fieldFluxState (G.F ∘ c.chart.symm) (G.Z ∘ c.chart.symm)
  have hq : ContDiffAt ℝ 2 q y := contDiffAt_id.prodMk
    ((c.scalar_contDiffAt_of_contMDiffAt_two G.Z hy (G.second_C2 hp _)).prodMk
      ((G.C3_chart hp c hy).fderiv_right (by norm_num)))
  have ht := (state_height_contDiffAt c data P.n P.positive (q y) hy).of_le
    (by norm_num : (2:ℕ∞ω) ≤ (⊤:ℕ∞))
  apply (ht.comp y hq).congr_of_eventuallyEq
  filter_upwards [c.chart.open_target.mem_nhds hy] with x hx
  exact P.height_eq_state c G.F G.Z hx ((G.regular.1 _).mdifferentiableAt one_ne_zero)

theorem LocalLimit.lapse_C2 (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    ContDiffAt ℝ 2 (P.lapse c G.F G.Z) y :=
  ((profileLapse_contDiff P.n).of_le (by norm_num : (2:ℕ∞ω) ≤ (⊤:ℕ∞))).contDiffAt.comp y
    (G.height_C2 hp c hy)

end JSPPenrose.FixedProfileJet.ExhaustionData
