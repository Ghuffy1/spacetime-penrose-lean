import JSPPenrose.ChartNaturalGrowth
import JSPPenrose.ScalarHessianMass

/-! A uniform quadratic bound in actual chart coordinates for the signed scalar part of the frozen equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseChartSourceMeas : MeasurableSpace M := borel M
local instance ResponseChartSourceBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap
variable [ConnectedSpace M]

theorem response_source_continuous (s : ℝ) (Z : A.Input) :
    ContinuousOn (A.responseSource s Z) (interior A.cut) := by
  obtain ⟨h₀,h₁,_,_,_⟩ := physical_two_end_penalty_weights A.c A.b A.geom.disjoint
    A.r₁ A.r₂ A.β A.hβ A.geom.first_exterior A.geom.second_exterior A.geom.core
  intro p hp
  have hn := mem_interior_iff_mem_nhds.mp hp
  let P := A.input s (A.scalar s Z).val Z.val.val
  exact (scalarLoad_continuousAt_two (dataAt data s) P.prescribed P.function P.scale P.hscale
    P.homotopy P.delta P.capillarity P.epsilon P.penaltySize P.sourceWeight P.penaltyZero P.penaltyOne
    P.penalty (Z.val.regular.contMDiffAt hn) ((A.solve_spec s (A.decode Z)).regular.contMDiffAt hn)
    (continuous_const.mul h₀.continuous).continuousAt h₀.continuous.continuousAt
    h₁.continuous.continuousAt A.pen).continuousWithinAt

theorem response_chart_source_bound (B : ℝ) (hb : 0 ≤ B)
    (e : SmoothCoordinateChart M) {D : Set SpatialPoint} (hc : IsCompact D) (ht : D ⊆ e.chart.target) :
    ∃ W > (0:ℝ), ∀ s ∈ Icc (0:ℝ) 4, ∀ Z : A.Input, ‖Z‖ ≤ B →
      ∀ x ∈ D, e.chart.symm x ∈ interior A.cut →
      |e.weightedSource data (A.responseSource s Z) x| ≤
        W * (1 + weakHessianSquare (classicalSecond ((A.scalar s Z).val ∘ e.chart.symm)) x) := by
  obtain ⟨L,hl,first⟩ := A.scalar_uniform_C1 B hb
  obtain ⟨C,hC,est⟩ := A.response_load_bounds B hb
  obtain ⟨H,hH,conv⟩ := compact_chart_hessian_growth data e hc ht L hl.le
  obtain ⟨V,hV⟩ := hc.exists_bound_of_continuousOn ((e.volumeDensity_continuousOn data).mono ht)
  let V' := max 1 V
  have hV' : 0 < V' := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨V'*(C*H),by positivity,?_⟩
  intro s hs Z hZ x hx hcut
  let p := e.chart.symm x
  let F := (A.scalar s Z).val
  have hreg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F p :=
    (A.solve_spec s (A.decode Z)).regular.contMDiffAt (mem_interior_iff_mem_nhds.mp hcut)
  have hgrad : data.tangentNorm p (data.gradient F p) ≤ L := by
    rw [← data.gradientWithin_eq_gradient_of_mem_interior A.cut F hcut]
    exact (((A.scalar s Z).norm_le_iff hl.le).mp (first s Z hZ) p (interior_subset hcut)).2
  have h := (est s hs Z hZ p hcut).1.trans (mul_le_mul_of_nonneg_left (conv F x hx hreg hgrad) hC.le)
  have hvol : |e.volumeDensity data x| ≤ V' := by
    rw [← Real.norm_eq_abs]; exact (hV x hx).trans (le_max_right _ _)
  rw [SmoothCoordinateChart.weightedSource,abs_mul]
  exact (mul_le_mul hvol h (abs_nonneg _) hV'.le).trans_eq (by dsimp only [F]; ring)

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
