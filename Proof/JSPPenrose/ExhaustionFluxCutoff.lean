import JSPPenrose.FluxCutoff
import JSPPenrose.EndCutCoordinates

/-! A single compact test which is constant on the core and tapers on both ends over an arbitrarily narrow annulus. -/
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


open FluxCutoff
def baseRadius := max 1 (max P.r₁ P.r₂)

omit [T2Space M] in
theorem baseRadius_pos : 0 < P.baseRadius := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

omit [T2Space M] in
theorem baseRadius_le : P.r₁ ≤ P.baseRadius ∧ P.r₂ ≤ P.baseRadius :=
  ⟨le_trans (le_max_left _ _) (le_max_right _ _),le_trans (le_max_right _ _) (le_max_right _ _)⟩

omit [T2Space M] in
theorem end_point (e : SmoothCoordinateChart M) (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    {x : SpatialPoint} (hx : P.baseRadius ≤ ‖x‖) : x ∈ e.chart.target := by
  rcases he with rfl|he
  · exact P.geom.first_exterior (P.baseRadius_le.1.trans hx)
  obtain rfl := mem_singleton_iff.mp he
  exact P.geom.second_exterior (P.baseRadius_le.2.trans hx)

def radialCutoff (R d : ℝ) (p : M) : ℝ := by
  classical
  exact if p ∈ P.c.chart.source then taper R d ‖P.c.chart p‖
    else if p ∈ P.b.chart.source then taper R d ‖P.b.chart p‖ else 1

omit [T2Space M] in
theorem cutoff_on (e : SmoothCoordinateChart M) (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    (R d : ℝ) {p : M} (hp : p ∈ e.chart.source) :
    P.radialCutoff R d p = taper R d ‖e.chart p‖ := by
  classical
  rcases he with rfl|he
  · simp only [radialCutoff,ite_eq_left hp]
  obtain rfl := mem_singleton_iff.mp he
  simp only [radialCutoff,ite_eq_right (Set.disjoint_left.mp P.geom.disjoint.symm hp),ite_eq_left hp]

omit [T2Space M] in
theorem cutoff_range (R d : ℝ) (p : M) : P.radialCutoff R d p ∈ Icc (0:ℝ) 1 := by
  unfold radialCutoff
  split_ifs <;> first | exact taper_range _ _ _ | exact ⟨zero_le_one,le_rfl⟩

omit [T2Space M] in
theorem cutoff_inside {R d : ℝ} (hd : 0 < d) {p : M} (hp : p ∈ P.cut R) :
    P.radialCutoff R d p = 1 := by
  unfold radialCutoff
  split_ifs with h h
  · exact taper_inner hd (not_lt.mp fun a => hp (Or.inl ⟨h,a⟩))
  · exact taper_inner hd (not_lt.mp fun a => hp (Or.inr ⟨h,a⟩))
  · rfl

omit [T2Space M] in
theorem cutoff_outside {R d : ℝ} (hd : 0 < d) {p : M} (hp : p ∉ P.cut (R+d)) :
    P.radialCutoff R d p = 0 := by
  classical
  rcases not_not.mp hp with ⟨h,a⟩|⟨h,a⟩
  · exact (P.cutoff_on P.c (by simp) _ _ h).trans (taper_outer hd a.le)
  · exact (P.cutoff_on P.b (by simp) _ _ h).trans (taper_outer hd a.le)

theorem cutoff_compact (R : ℝ) {d : ℝ} (hd : 0 < d) : HasCompactSupport (P.radialCutoff R d) := by
  have h := P.cut_compact (R+d)
  refine h.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ h.isClosed)
  intro p hp
  by_contra hn
  exact hp (P.cutoff_outside hd hn)

omit [T2Space M] in
theorem cutoff_core {R d : ℝ} (hR : P.baseRadius ≤ R) (hd : 0 < d)
    {p : M} (hp : p ∉ P.c.chart.source ∪ P.b.chart.source) :
    P.radialCutoff R d =ᶠ[𝓝 p] (fun _ => 1) := by
  filter_upwards [mem_interior_iff_mem_nhds.mp (P.geom.core hp)] with q hq
  exact P.cutoff_inside hd (twoEndTruncation_mono P.c P.b
    (P.baseRadius_le.1.trans hR) (P.baseRadius_le.2.trans hR) hq)

omit [T2Space M] in
theorem cutoff_smooth {R d : ℝ} (hR : P.baseRadius ≤ R) (hd : 0 < d) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (P.radialCutoff R d) := by
  intro p
  by_cases hp : p ∈ P.c.chart.source ∪ P.b.chart.source
  · obtain ⟨e,he,h⟩ : ∃ e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)), p ∈ e.chart.source := by
      rcases hp with h | h
      · exact ⟨P.c,by simp,h⟩
      · exact ⟨P.b,by simp,h⟩
    have hs := (smooth_radial (P.baseRadius_pos.trans_le hR) hd).contMDiff.contMDiffAt
      (x:=e.chart p)
    apply (hs.comp p (e.chart_smooth.contMDiffAt
      (e.chart.open_source.mem_nhds h))).congr_of_eventuallyEq
    exact eventuallyEq_of_mem (e.chart.open_source.mem_nhds h) (fun _ a => P.cutoff_on e he R d a)
  exact (contMDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq (P.cutoff_core hR hd hp)

end JSPPenrose.FixedProfileJet.ExhaustionData
