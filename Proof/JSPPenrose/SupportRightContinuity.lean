import JSPPenrose.SupportIntersection
import JSPPenrose.SupportRegion

/-! Right continuity of the largest weak support region inside a fixed closed set, including empty regions. -/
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


open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Exterior
variable {c : SmoothCoordinateChart M} {f : M → ℝ} {y : SpatialPoint}
  {s k : ℝ} {Ω D : Set M} {p : M}

variable {E K : Set M} {φ : SpatialPoint → ℝ}

theorem supportRegion_inter (data : SmoothInitialData M) (s k : ℝ) (hK : IsClosed K) :
    (⋂ i, supportRegion data s (k + slack i) K) = supportRegion data s k K := by
  let A := fun i => supportRegion data s (k + slack i) K
  have ha : Antitone A := fun _ _ h =>
    supportRegion_mono data s K (add_le_add_right (slack_anti h) _)
  have hc (i : ℕ) : IsClosed (A i) := supportRegion_closed _ _ _ _
  have hv : Tendsto (fun i => k + slack i) atTop (𝓝 k) := by
    simpa only [add_zero] using slack_zero.const_add k
  have h := expansion_iInter ha hc hv (fun i => supportRegion_bound data s _ K)
  apply Subset.antisymm
  · exact h.subset_region (isClosed_iInter hc)
      ((iInter_subset A 0).trans (supportRegion_subset _ _ _ hK))
  · exact subset_iInter fun i =>
      supportRegion_mono data s K (le_add_of_nonneg_right (slack_pos i).le)

theorem supportRegion_right (hK : IsClosed K) (hE : IsCompact E)
    (he : Disjoint E (supportRegion data s k K)) :
    ∃ δ > (0:ℝ), ∀ b ≤ k + δ, Disjoint E (supportRegion data s b K) := by
  let A := fun i => supportRegion data s (k + slack i) K
  have ha : Antitone A := fun _ _ h =>
    supportRegion_mono data s K (add_le_add_right (slack_anti h) _)
  rw [← supportRegion_inter data s k hK] at he
  obtain ⟨i,hi⟩ := compact_avoids_decreasing hE A ha (fun _ => supportRegion_closed _ _ _ _)
    (fun _ hp => Set.disjoint_left.mp he hp)
  refine ⟨slack i,slack_pos i,fun b hb => Set.disjoint_left.mpr fun p hp h => ?_⟩
  exact hi p hp (supportRegion_mono data s K hb h)

theorem supportRegion_shield (hK : IsClosed K) (hE : IsCompact E)
    (he : Disjoint E (supportRegion data s k K)) :
    ∃ δ > (0:ℝ), ∀ D ⊆ K, IsClosed D → ExpansionBound data s (k+δ) D → Disjoint E D := by
  obtain ⟨δ,hδ,h⟩ := supportRegion_right hK hE he
  exact ⟨δ,hδ,fun _ hi hc hb => (h _ le_rfl).mono_right (hb.subset_region hc hi)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
