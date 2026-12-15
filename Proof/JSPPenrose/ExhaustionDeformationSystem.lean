import JSPPenrose.DeformationSystem

/-! The geometric and finite-jet data attached to the classical solution coincide through the height covector and trace. -/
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

open Deformation

variable {P}

def LocalLimit.system (G : P.LocalLimit) (c : SmoothCoordinateChart M) : Deformation.System :=
  ⟨c.metricInCoordinates data,c.tensorInCoordinates data,G.F ∘ c.chart.symm,G.Z ∘ c.chart.symm,
    P.hChart c G.F G.Z,P.n,P.positive,P.τ⟩

theorem LocalLimit.system_trace (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    let S := G.system c
    FixedProfileJet.traceValue (S.inv y) (S.K y) S.n S.hn (S.jet y) = S.F y := by
  obtain ⟨hf,tr⟩ := G.first_equation
  have h : SolvesFirstTrace Set.univ data G.F G.Z 1 P.n P.τ P.positive :=
    solves_first_trace_of_intrinsic_equation _ _ _ _ _ _ _ _ hf.contMDiffOn (fun x _ => tr x)
  have v := (h c y hy ⟨by simp,P.geom.interior _⟩).2
  rw [one_smul] at v
  exact v

theorem LocalLimit.system_height (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    let S := G.system c
    FixedProfileJet.height (S.inv y) S.n S.hn (S.jet y) = S.t y := by
  have hf := G.first_equation.1 (c.chart.symm y)
  have hx := c.scalar_contDiffAt_of_contMDiffAt_two G.F hy hf
  change FixedProfileJet.height (c.metricInCoordinates data y)⁻¹ P.n P.positive
    (chartFirstJet c data G.F G.Z y) = _
  unfold FixedProfileJet.height
  rw [chart_first_jet_eq_local_jet c data G.F G.Z y hx,← chart_slope_eq_coordinate_jet c data _ _ y hy,
    c.profileSlopeSquareInChart_eq_tangentNorm_sq data G.F hy (hf.mdifferentiableAt (by norm_num)),
    Real.sqrt_sq (data.tangentNorm_nonneg _ _)]
  rfl

theorem LocalLimit.system_patch (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    (G.system c).Matches y := by
  have hg : ∀ᶠ x in 𝓝 y, (c.metricInCoordinates data x).PosDef := by
    filter_upwards [c.chart.open_target.mem_nhds hy] with x hx
    exact c.metricInCoordinates_posDef data hx
  refine ⟨⟨hg,(fun i j => funext fun x => c.metricInCoordinates_symmetric data x i j),
    (c.metricInCoordinates_contDiffAt data hy).of_le (by norm_num),G.lapse_C2 hp c hy,
    G.C3_chart hp c hy,G.height_C2 hp c hy⟩,
    (c.tensorInCoordinates_contDiffAt data hy).of_le (by norm_num),
    Matrix.IsSymm.ext (fun i j => c.tensorInCoordinates_symmetric data y j i),
    G.system_height c hy,?_,G.system_trace c hy⟩
  exact original_chart_height_covector c data G.F G.Z P.n P.positive y hy
    (G.first_equation.1 _) (G.regular.2 _)

end JSPPenrose.FixedProfileJet.ExhaustionData
