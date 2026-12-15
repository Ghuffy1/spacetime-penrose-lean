import JSPPenrose.ExteriorEquations

/-! Identification of the tensor-free coordinate equations with the two genuine physical equations on the moving truncations. -/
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


open Exterior
def endParameters : Exterior.Parameters :=
  ⟨P.n,P.positive,P.τ,P.δ,P.κ,P.ε,P.size,P.penalty,P.pen⟩

def endFields (c : SmoothCoordinateChart M) (F Z : M → ℝ) : Exterior.Fields :=
  ⟨c.metricInCoordinates data,F ∘ c.chart.symm,Z ∘ c.chart.symm,
    P.weight 4 ∘ c.chart.symm,P.weight (2*P.β) ∘ c.chart.symm⟩

omit [T2Space M] in
theorem chart_flux_representation (c : SmoothCoordinateChart M) (F Z : M → ℝ)
    {x : SpatialPoint} (hx : x ∈ c.chart.target) (hK : c.tensorInCoordinates data x = 0) :
    let U := P.endFields c F Z
    (fun i => P.chartFlux c F Z i x) = coordinateFlux (P.endParameters.B U) U.z x := by
  intro U
  let D := P.endParameters
  let j := joinChartJet U.g U.f U.z x
  let g := (U.g x)⁻¹
  let W := FixedProfileJet.conformalWeight g D.n D.hn j
  let A := tracePrincipal g D.n D.hn j
  let T := c.tensorInCoordinates data x
  have h : A.PosDef := tracePrincipal_posDef _ (c.metricInCoordinates_posDef data hx).inv _ _ _
  have sym (i k) : A i k = A k i := h.isHermitian.isSymm.apply _ _
  funext k
  change vol (U.state x) * (W * (∑ i, A i k * (4 * partialDerivative i U.z x)) +
    FixedProfileJet.vectorLoad g T D.n D.hn 0 j k) = _
  have zero : FixedProfileJet.vectorLoad g T D.n D.hn 0 j = 0 := by
    simp [T,hK,FixedProfileJet.vectorLoad,tensorDrift,tensorPairing]
  rw [zero,Pi.zero_apply,add_zero,Finset.mul_sum,Finset.mul_sum]
  change _ = ∑ i, (4 * vol (U.state x) * W * A k i) * partialDerivative i U.z x
  exact Finset.sum_congr rfl fun i _ => by rw [sym i k]; ring

omit [T2Space M] in
theorem chart_bulk_representation (c : SmoothCoordinateChart M) (F Z : M → ℝ)
    {x : SpatialPoint} (hf : ContDiffAt ℝ 2 (F ∘ c.chart.symm) x) (hK : c.tensorInCoordinates data x = 0) :
    let U := P.endFields c F Z
    P.chartBulk c F Z x = P.endParameters.secondRhs U x := by
  intro U
  rw [Exterior.Parameters.secondRhs,← Exterior.Parameters.source_eq]
  unfold chartBulk canonicalCoordinateBulk
  rw [hK,← chart_first_jet_eq_local_jet c data F Z x hf]
  rfl

variable {P}
theorem Solution.end_trace (u : P.Solution) (c : SmoothCoordinateChart M)
    {x : SpatialPoint} (hx : x ∈ c.chart.target) (hK : c.tensorInCoordinates data x = 0)
    (hi : c.chart.symm x ∈ interior (P.cut u.r)) :
    let U := P.endFields c u.F u.Z
    L (P.endParameters.A U) U.f x = P.endParameters.firstRhs U x := by
  intro U
  obtain ⟨_,tr⟩ := P.first_trace u c x hx ⟨hi,P.geom.interior _⟩
  rw [hK,smul_zero] at tr
  exact P.endParameters.first_eq U tr

theorem Solution.solves_end (u : P.Solution) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {x : SpatialPoint} (hx : x ∈ c.chart.target)
    (hK : ∀ᶠ y in 𝓝 x, c.tensorInCoordinates data y = 0)
    (hi : c.chart.symm x ∈ interior (P.cut u.r)) :
    P.endParameters.Solves (P.endFields c u.F u.Z) x := by
  have hf : ContDiffAt ℝ 3 (u.F ∘ c.chart.symm) x :=
    pullback_regular c hx (k:=3) (u.first_C3 hp _ hi)
  refine ⟨c.metricInCoordinates_contDiffAt data hx,c.metricInCoordinates_posDef data hx,hf,
    c.scalar_contDiffAt_of_contMDiffAt_two u.Z hx (u.second_C2 hp _ hi),?_,?_⟩
  · filter_upwards [u.chart_neighborhood c hx hi,hK] with y hy hk
    exact u.end_trace c hy.1 hk hy.2
  let U := P.endFields c u.F u.Z
  have eq : (fun y i => P.chartFlux c u.F u.Z i y) =ᶠ[𝓝 x] coordinateFlux (P.endParameters.B U) U.z := by
    filter_upwards [c.chart.open_target.mem_nhds hx,hK] with y hy hk
    exact P.chart_flux_representation c u.F u.Z hy hk
  rw [← P.chart_bulk_representation c u.F u.Z (hf.of_le (by norm_num)) hK.self_of_nhds,← u.classical_second hp c hx hi]
  unfold spatialDivergence
  rw [eq.fderiv_eq]

end JSPPenrose.FixedProfileJet.ExhaustionData
