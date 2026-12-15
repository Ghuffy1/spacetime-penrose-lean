import JSPPenrose.CutC1ExtensionGluing
import JSPPenrose.PreparedC1PrescriptionRepresentative

/-! Extension of C¹ data specified just on the closed two-ended cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.ChartComparison
open Set Filter MeasureTheory Manifold Metric FixedProfileJet OuterAtlas ManifoldMixedGraph IntrinsicH1
open scoped Topology Manifold ContDiff RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

private theorem local_extension_on_sphere (data : SmoothInitialData M) (a b : SmoothCoordinateChart M)
    (hdis : Disjoint a.chart.source b.chart.source) (r t : ℝ) (hr : 0 < r)
    (p : M) (hp : p ∈ a.chart.source) (Z : M → ℝ) :
    let D := twoEndTruncation a b r t
    p ∈ D → p ∉ interior D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D →
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ Y : M → ℝ,
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Y U ∧ EqOn Y Z (U ∩ D) := by
  intro D member exterior hz
  have side (y : M) (hy : y ∈ a.chart.source) : y ∈ D ↔ ‖a.chart y‖ ≤ r := by
    have disj := Set.disjoint_left.mp hdis hy
    change ¬((y ∈ a.chart.source ∧ r < ‖a.chart y‖) ∨ (y ∈ b.chart.source ∧ t < ‖b.chart y‖)) ↔ _
    simp [hy,disj]
  have image : a.chart.IsImage D (closedBall (0 : SpatialPoint) r) :=
    fun y hy => by simpa only [mem_closedBall,dist_zero_right] using (side y hy).symm
  have inside := image.interior
  rw [interior_closedBall (0 : SpatialPoint) hr.ne'] at inside
  have inner : p ∈ interior D ↔ ‖a.chart p‖ < r := by
    simpa only [mem_ball,dist_zero_right] using (inside hp).symm
  have sphere := le_antisymm ((side p hp).mp member) (le_of_not_gt fun gt => exterior (inner.mpr gt))
  obtain ⟨chart,inChart,_,_,_,_,face,_⟩ :=
    exists_two_ended_outer_sphere_patch data a b hdis r t hr (a.chart p) sphere (a.chart.map_source hp)
  rw [a.chart.left_inv hp] at inChart
  apply exists_local_C1_extension_of_flat_chart chart D _ hz ⟨inChart,member⟩
  intro y hy
  simpa only [chart.chart.left_inv hy] using (face (chart.chart y) (chart.chart.map_source hy)).2.1

theorem exists_C1_extension_on_prepared_two_end_cut (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∀ (Z : M → ℝ), ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D →
      ∃ Y : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Y ∧ EqOn Y Z D ∧
        ∀ p ∈ D, data.gradient Y p = data.gradientWithin D Z p := by
  intro D Z hZ
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial
    geometry.first_exterior geometry.second_exterior
  let : SecondCountableTopology M := second_countable_of_two_end_cut c b R T compact
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  have core := geometry.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT))
  have unique := uniqueMDiffOn_twoEndTruncation c b geometry.disjoint R T hR hT core
  obtain ⟨Y,smooth,agree⟩ := exists_global_C1_extension_of_local D compact.isClosed Z (by
    intro p hp
    by_cases hin : p ∈ interior D
    · exact ⟨interior D,isOpen_interior,hin,Z,hZ.mono interior_subset,fun _ _ => rfl⟩
    by_cases hc : p ∈ c.chart.source
    · exact local_extension_on_sphere data c b geometry.disjoint R T hR p hc Z hp hin hZ
    by_cases hb : p ∈ b.chart.source
    · have swap : twoEndTruncation b c T R = D := twoEndTruncation_comm b c T R
      simpa only [swap] using (local_extension_on_sphere data b c geometry.disjoint.symm T R hT p hb Z
        (swap.symm ▸ hp) (by rwa [swap]) (by rwa [swap]))
    exact (hin (core (show p ∈ (c.chart.source ∪ b.chart.source)ᶜ from fun h => h.elim hc hb))).elim)
  refine ⟨Y,smooth,agree,?_⟩
  intro p hp
  rw [← data.gradientWithin_eq_gradient_of_uniqueMDiffAt (unique p hp) (smooth.mdifferentiableAt one_ne_zero)]
  exact data.gradientWithin_eq_of_eqOn agree hp

end JSPPenrose.ChartComparison
