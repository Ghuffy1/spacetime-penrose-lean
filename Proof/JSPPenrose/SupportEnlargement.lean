import JSPPenrose.SupportChart

/-! Adding a compact coordinate sublevel to an admissible set when all new surface points satisfy the expansion bound. -/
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

variable [T2Space M] {r a : ℝ}

theorem enlarge_support (hD : ExpansionBound data s k D) (hd : IsClosed D) (hi : D ⊆ K)
    (hr : 0 < r) (hc : closedBall y r ⊆ c.chart.target)
    (hK : ∀ z ∈ closedBall y r, c.chart.symm z ∈ K)
    (hφ : ∀ z ∈ closedBall y r, ContDiffAt ℝ 2 φ z)
    (hv : ∀ z ∈ closedBall y r, grad φ z ≠ 0)
    (he : ∀ z ∈ closedBall y r, chartExpansion data c s φ z ≤ k)
    (ha : φ y < a) (hs : ∀ z ∈ sphere y r, φ z ≤ a → c.chart.symm z ∈ D) :
    ∃ E ⊆ K, IsClosed E ∧ ExpansionBound data s k E ∧ D ⊆ E ∧ E ∈ 𝓝 (c.chart.symm y) := by
  let S := closedBall y r ∩ φ ⁻¹' Iic a
  let E := D ∪ c.chart.symm '' S
  have hcont : ContinuousOn φ (closedBall y r) :=
    fun z hz => (hφ z hz).continuousAt.continuousWithinAt
  have hS : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic) inter_subset_left
  have hsub : E ⊆ K := union_subset hi (image_subset_iff.mpr fun z hz => hK z hz.1)
  have hcl : IsClosed E := hd.union (hS.image_of_continuousOn
    (c.chart.continuousOn_symm.mono (inter_subset_left.trans hc))).isClosed
  refine ⟨E,hsub,hcl,?_,subset_union_left,?_⟩
  · intro e w hw hp
    suffices hb : BoundAt data s k E (e.chart.symm w) from hb e w hw rfl
    by_cases h : e.chart.symm w ∈ D
    · exact (hD.point h).enlarge (Eventually.of_forall fun _ => Or.inl)
    obtain ⟨z,hz,heq⟩ := hp.resolve_left h
    have hb : z ∈ ball y r := by
      apply mem_ball.mpr
      apply (mem_closedBall.mp hz.1).lt_of_ne
      exact fun hh => h (heq ▸ hs z (mem_sphere.mpr hh) hz.2)
    rw [← heq]
    apply boundAt_of_chart_sublevel (hc hz.1) (hφ z hz.1) (hv z hz.1) _ (he z hz.1)
    filter_upwards [isOpen_ball.mem_nhds hb] with u hu hle
    exact Or.inr ⟨u,⟨ball_subset_closedBall hu,hle.trans hz.2⟩,rfl⟩
  · have hy := mem_closedBall_self hr.le (x:=y)
    have hs' : S ∈ 𝓝 y := inter_mem (closedBall_mem_nhds y hr)
      ((hφ y hy).continuousAt.preimage_mem_nhds (Iic_mem_nhds ha))
    have ht := c.chart.map_target (hc hy)
    have h' : c.chart ⁻¹' S ∈ 𝓝 (c.chart.symm y) :=
      (c.chart.continuousAt ht).preimage_mem_nhds (by rwa [c.chart.right_inv (hc hy)])
    exact mem_of_superset (inter_mem (c.chart.open_source.mem_nhds ht) h') fun p hp =>
      Or.inr ⟨c.chart p,hp.2,c.chart.left_inv hp.1⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
