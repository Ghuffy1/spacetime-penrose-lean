import JSPPenrose.SupportMaximum

/-! Decreasing closed intersections preserve the support bound at the limit of the expansion thresholds. -/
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

theorem expansion_iInter {U : ℕ → Set M} (ha : Antitone U)
    (hc : ∀ i, IsClosed (U i)) {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 k))
    (h : ∀ i, ExpansionBound data s (v i) (U i)) :
    ExpansionBound data s k (⋂ i, U i) := by
  by_contra hn
  obtain ⟨b,hb,B,hx,a,ha',hsep⟩ := barrier_of_violation hn
  let S := sphere B.x B.r
  have hs : IsCompact S := isCompact_sphere _ _
  have hp : ContinuousOn B.φ S := fun z hz =>
    (B.smooth z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
  have hK : IsCompact (S ∩ B.φ ⁻¹' Ici a) := hs.of_isClosed_subset
    (hp.preimage_isClosed_of_isClosed hs.isClosed isClosed_Ici) inter_subset_left
  let A := fun i => S ∩ B.c.chart.symm ⁻¹' U i
  have hA : Antitone A := fun _ _ hij _ hz => ⟨hz.1,ha hij hz.2⟩
  have hAc (i : ℕ) : IsClosed (A i) :=
    (B.c.chart.continuousOn_symm.mono (sphere_subset_closedBall.trans B.inside)).preimage_isClosed_of_isClosed
      hs.isClosed (hc i)
  obtain ⟨n,hn⟩ := compact_avoids_decreasing hK A hA hAc (by
    intro z hz h'
    exact (hsep z hz.1 (mem_iInter.mpr fun i => (mem_iInter.mp h' i).2)).not_ge hz.2)
  obtain ⟨i,hi,hb'⟩ := ((eventually_ge_atTop n).and (hv.eventually_lt_const hb)).exists
  apply ha'.not_ge
  apply B.avoids (hc i) ((h i).mono_level hb'.le) _
    (mem_closedBall_self B.positive.le) (mem_iInter.mp hx i)
  intro z hz hu
  exact le_of_not_gt fun he => hn z ⟨hz,he.le⟩ ⟨hz,ha hi hu⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
