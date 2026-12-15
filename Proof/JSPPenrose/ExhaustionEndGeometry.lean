import JSPPenrose.ExhaustionEndMetric

/-! The original tensor is zero outside a fixed compact set. Both ends therefore obey the same homogeneous equation beyond a fixed radius. -/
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


open Bornology

theorem beyond_compact (e : SmoothCoordinateChart M) (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M)))
    {K : Set M} (hk : IsCompact K) :
    ∀ᶠ y in cocompact SpatialPoint, e.chart.symm y ∉ K := by
  obtain ⟨r,hr⟩ := (P.covers_compact hk).exists
  filter_upwards [(P.end_conditions e he).1,tendsto_norm_cocompact_atTop.eventually_gt_atTop r] with y hy hr'
  intro hit
  have out : e.chart.symm y ∈ chartOuterTail e r :=
    ⟨e.chart.map_target hy,by simpa only [mem_ofPred_eq,e.chart.right_inv hy] using hr'⟩
  have excl := interior_subset (hr hit)
  rcases he with rfl|he
  · exact excl (Or.inl out)
  obtain rfl := mem_singleton_iff.mp he
  exact excl (Or.inr out)

theorem exterior_region (e : SmoothCoordinateChart M) (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) :
    let g := e.metricInCoordinates data
    ∃ r > (0:ℝ), ∀ y : SpatialPoint, r < ‖y‖ →
      y ∈ e.chart.target ∧ e.tensorInCoordinates data y = 0 ∧
      ‖(g y)⁻¹‖ ≤ 2 ∧ ‖fderiv ℝ g y‖ ≤ 1 := by
  intro g
  obtain ⟨tg,decay⟩ := P.end_conditions e he
  obtain ⟨K,hk,supp⟩ := P.geom.tensor_support
  obtain ⟨S,hs,out⟩ := mem_cocompact.mp
    (tg.and ((P.beyond_compact e he hk).and (end_metric_bounds g decay P.geom.positive_rate)))
  obtain ⟨r,hr,bound⟩ := hs.isBounded.exists_pos_norm_le
  refine ⟨r,hr,?_⟩
  intro y hy
  obtain ⟨ht,hy',hb⟩ := out (show y ∉ S from fun h => (bound y h).not_gt hy)
  refine ⟨ht,?_,hb⟩
  ext i k
  simp [SmoothCoordinateChart.tensorInCoordinates,supp _ hy']

theorem exterior_balls (e : SmoothCoordinateChart M) (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) :
    let g := e.metricInCoordinates data
    ∃ r > (0:ℝ), ∀ x : SpatialPoint, r < ‖x‖ → ∀ y ∈ closedBall x (‖x‖/2),
      y ∈ e.chart.target ∧ e.tensorInCoordinates data y = 0 ∧
      ‖(g y)⁻¹‖ ≤ 2 ∧ ‖fderiv ℝ g y‖ ≤ 1 := by
  intro g
  obtain ⟨r,hr,h⟩ := P.exterior_region e he
  refine ⟨2*r,by positivity,?_⟩
  intro x hx y hy
  have d : ‖y-x‖ ≤ ‖x‖/2 := by simpa only [mem_closedBall,dist_eq_norm] using hy
  exact h y (by linarith only [hx,(abs_le.mp (abs_norm_sub_norm_le y x)).1,d])

end JSPPenrose.FixedProfileJet.ExhaustionData
