import JSPPenrose.ExhaustionTotalError
import JSPPenrose.CompactInteriorChartPartition

/-! Compactly supported chart tests on the double and countable compact exhaustion. -/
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
theorem sigma_compact : SigmaCompactSpace M := by
  refine ⟨fun m : ℕ => P.cut m, fun _ => P.cut_compact _, eq_univ_of_forall ?_⟩
  intro x
  obtain ⟨m,h⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (P.covers_compact (isCompact_singleton (x:=x))))).exists
  exact mem_iUnion.mpr ⟨m,interior_subset (h rfl)⟩

omit [T2Space M] in
theorem pullback_regular (c : SmoothCoordinateChart M) {x : SpatialPoint} (hx : x ∈ c.chart.target)
    {φ : M → ℝ} {k : ℕ∞} (hφ : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) k φ (c.chart.symm x)) :
    ContDiffAt ℝ k (φ ∘ c.chart.symm) x :=
  (hφ.comp x ((c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hx)).of_le
    (by simp))).contDiffAt

omit [T2Space M] in
theorem chart_test (c : SmoothCoordinateChart M) {φ : M → ℝ}
    (hφ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ c.chart.source) :
    ∃ ψ : SpatialPoint → ℝ, ContDiff ℝ (⊤:ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ c.chart.target ∧ EqOn ψ (φ ∘ c.chart.symm) c.chart.target := by
  let ψ := c.chart.target.indicator (φ ∘ c.chart.symm)
  have eq : EqOn ψ (φ ∘ c.chart.symm) c.chart.target := fun _ h => indicator_of_mem h _
  have compact : IsCompact (c.chart '' tsupport φ) :=
    hc.image_of_continuousOn (c.chart.continuousOn.mono hs)
  have sub : tsupport ψ ⊆ c.chart '' tsupport φ := by
    apply closure_minimal _ compact.isClosed
    intro x hx
    by_cases ht : x ∈ c.chart.target
    · refine ⟨c.chart.symm x,subset_tsupport _ ?_,c.chart.right_inv ht⟩
      exact fun hn => hx ((eq ht).trans hn)
    exact False.elim (hx (indicator_of_notMem ht _))
  have target : tsupport ψ ⊆ c.chart.target := sub.trans (image_subset_iff.mpr
    (fun _ h => c.chart.map_source (hs h)))
  refine ⟨ψ,contDiff_iff_contDiffAt.mpr ?_,compact.of_isClosed_subset (isClosed_tsupport _) sub,target,eq⟩
  intro x
  by_cases ht : x ∈ c.chart.target
  · exact (pullback_regular c ht (k:=(⊤:ℕ∞)) (hφ _)).congr_of_eventuallyEq
      (eq.eventuallyEq_of_mem (c.chart.open_target.mem_nhds ht))
  exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (mt (@target x) ht))

end JSPPenrose.FixedProfileJet.ExhaustionData
