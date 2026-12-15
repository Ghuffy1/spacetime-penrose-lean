import JSPPenrose.PhysicalCutoffComplete
import JSPPenrose.PhysicalRadialLipschitz

/-! Completeness follows from the two prepared ends and compact truncations. -/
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


include P in
theorem background_complete : data.IsComplete := by
  obtain ⟨K,hK,h⟩ := uniform_taper
  apply complete_of_slopes data (mul_pos (by norm_num : (0:ℝ≥0) < 2) hK)
  intro p
  obtain ⟨R,hR,hc,hb,hi⟩ := ((eventually_ge_atTop P.baseRadius).and
    ((P.cutoff_slope_end P.c (by simp) h).and ((P.cutoff_slope_end P.b (by simp) h).and
      (P.covers_compact (isCompact_singleton (x:=p)))))).exists
  refine ⟨P.radialCutoff R 1,P.cutoff_smooth hR zero_lt_one,?_,
    P.cutoff_inside zero_lt_one (interior_subset (hi (mem_singleton p))),
    P.cutoff_compact R zero_lt_one⟩
  intro q
  rw [NNReal.coe_mul,NNReal.coe_ofNat]
  by_cases hq : q ∈ P.c.chart.source ∪ P.b.chart.source
  · exact hq.elim (hc q) (hb q)
  rw [gradient_zero_near (P.cutoff_core hR zero_lt_one hq),data.tangentNorm_zero]
  positivity

end JSPPenrose.FixedProfileJet.ExhaustionData
