import JSPPenrose.ResponseChartSource
import JSPPenrose.HomotopyUniformStrong
import JSPPenrose.FrozenInteriorDivergence

/-! Identify the weighted drift alone by canceling the unchanged principal part at homotopy value one. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance DriftStateIdentificationMeas : MeasurableSpace M := borel M
local instance DriftStateIdentificationBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open IntrinsicFixedProfileSecondMap

theorem weighted_drift_as_state (e : SmoothCoordinateChart M) (d : SmoothInitialData M)
    (Z F : M → ℝ) (scale s : ℝ) (hs : 0 < scale) {x : SpatialPoint} (hx : x ∈ e.chart.target)
    (hF : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) F (e.chart.symm x)) (k : SpatialIndex) :
    e.weightedDrift d (IntrinsicFixedProfileSecondMap.vectorLoad d Z F scale hs s) x k =
      max (1-s) 0 * (secondFluxStateMaps e d scale hs
        (fieldFluxState (F ∘ e.chart.symm) (Z ∘ e.chart.symm) x)).2 k := by
  have h (t : ℝ) := e.canonical_flux_eq_original_weighted_fields d Z F scale t hs hx hF k
  have eq (t : ℝ) := (canonical_coordinate_flux_eq e d scale t hs (F ∘ e.chart.symm)
    (Z ∘ e.chart.symm) (e.tensorInCoordinates d) x hx k).symm.trans (h t)
  have zeroDrift :
      e.weightedDrift d (IntrinsicFixedProfileSecondMap.vectorLoad d Z F scale hs 1) x k = 0 := by
    simp [SmoothCoordinateChart.weightedDrift,IntrinsicFixedProfileSecondMap.vectorLoad]
  have e₁ := eq 1
  have e₂ := eq s
  rw [← (second_flux_state_matches e d scale 1 hs _ _ x k).2,sub_self,max_self,zero_mul,
    zeroDrift,add_zero,add_zero] at e₁
  rw [← (second_flux_state_matches e d scale s hs _ _ x k).2,e₁] at e₂
  exact (add_left_cancel e₂).symm

variable [ConnectedSpace M]

theorem response_drift_as_state (e : SmoothCoordinateChart M) (s : ℝ) (Z : A.Input)
    {x : SpatialPoint} (hx : x ∈ e.chart.target) (hi : e.chart.symm x ∈ interior A.cut)
    (k : SpatialIndex) :
    e.weightedDrift data (A.responseDrift s Z) x k =
      max (1-s) 0 * (secondFluxStateMaps e (dataAt data s) A.n A.positive
        (fieldFluxState ((A.scalar s Z).val ∘ e.chart.symm) (Z.val.val ∘ e.chart.symm) x)).2 k := by
  exact weighted_drift_as_state e (dataAt data s) Z.val.val (A.scalar s Z).val A.n s A.positive hx
    (((A.solve_spec s (A.decode Z)).regular.contMDiffAt
      (mem_interior_iff_mem_nhds.mp hi)).mdifferentiableAt (by norm_num)) k

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
