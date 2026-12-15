import JSPPenrose.SupportChartLeaf
import JSPPenrose.PhysicalAxialRegion

/-! The radial coordinate on both ends and its continuity outside the interior of a large cut. -/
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


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {u : ℕ → P.Solution} {x : ℕ → SpatialPoint}


open Classical in
def outerRadius (P : ExhaustionData data) (p : M) :=
  if p ∈ P.c.chart.source then ‖P.c.chart p‖ else ‖P.b.chart p‖

omit [T2Space M] in
theorem outerRadius_eq (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) {p : M}
    (hp : p ∈ e.chart.source) : P.outerRadius p = ‖e.chart p‖ := by
  rcases mem_insert_iff.mp he with rfl|hb
  · rw [outerRadius,ite_eq_left hp]
  · rw [mem_singleton_iff] at hb
    subst e
    rw [outerRadius,ite_eq_right (fun h => Set.disjoint_left.mp P.geom.disjoint h hp)]

omit [T2Space M] in
theorem outerRadius_near (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) {p : M}
    (hp : p ∈ e.chart.source) :
    ContinuousAt P.outerRadius p ∧ ∀ᶠ q in 𝓝 p, P.outerRadius q = ‖e.chart q‖ := by
  have h : P.outerRadius =ᶠ[𝓝 p] (fun q => ‖e.chart q‖) :=
    (e.chart.open_source.eventually_mem hp).mono fun _ h => outerRadius_eq he h
  exact ⟨(e.chart.continuousAt hp).norm.congr h.symm,h⟩

omit [T2Space M] in
theorem outerRadius_le {p : M} {r : ℝ} (hp : p ∈ P.cut r)
    (hs : p ∈ P.c.chart.source ∪ P.b.chart.source) : P.outerRadius p ≤ r := by
  rcases hs with h|h
  · rw [outerRadius_eq (e:=P.c) (by simp) h]
    exact le_of_not_gt fun h' => hp (Or.inl ⟨h,h'⟩)
  · rw [outerRadius_eq (e:=P.b) (by simp) h]
    exact le_of_not_gt fun h' => hp (Or.inr ⟨h,h'⟩)

omit [T2Space M] in
theorem in_cut_of_radius {p : M} {r : ℝ} (hp : P.outerRadius p ≤ r) : p ∈ P.cut r := by
  rintro (⟨h,h'⟩|⟨h,h'⟩)
  · rw [outerRadius_eq (e:=P.c) (by simp) h] at hp
    exact (show r < ‖P.c.chart p‖ from h').not_ge hp
  · rw [outerRadius_eq (e:=P.b) (by simp) h] at hp
    exact (show r < ‖P.b.chart p‖ from h').not_ge hp

theorem large_outer_radius (P : ExhaustionData data) :
    ∀ᶠ r : ℝ in atTop, ∀ p ∉ interior (P.cut r),
      r ≤ P.outerRadius p ∧ ∃ e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M)), p ∈ e.chart.source := by
  filter_upwards [P.covers_compact P.geom.initial] with r hr p hp
  have h : p ∈ P.c.chart.source ∪ P.b.chart.source := by
    by_contra hn
    exact hp (hr (interior_subset (P.geom.core hn)))
  have he : ∃ e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M)), p ∈ e.chart.source := by
    rcases h with h|h
    · exact ⟨P.c,by simp,h⟩
    · exact ⟨P.b,by simp,h⟩
  refine ⟨le_of_not_gt ?_,he⟩
  intro hlt
  obtain ⟨e,he,hp'⟩ := he
  have ho := (outerRadius_near he hp').1.eventually_lt_const hlt
  exact hp (mem_interior_iff_mem_nhds.mpr (ho.mono fun _ h => in_cut_of_radius h.le))

end JSPPenrose.FixedProfileJet.ExhaustionData
