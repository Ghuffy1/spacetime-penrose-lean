import JSPPenrose.TwoEndSphereLocalizedH01
import JSPPenrose.LocalizedC1GraphGradientBound

/-! Coordinates, zero trace, and a gradient bound for the local Sobolev
representative at every boundary point of the prepared two-ended cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding
open JSPPenrose.NonlinearEvans
open JSPPenrose.NeumannReflection FixedProfileJet OuterAtlas ChartComparison
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance twoEndGraphMeas : MeasurableSpace M := borel M
local instance twoEndGraphBorel : BorelSpace M := ⟨rfl⟩

theorem prepared_two_end_boundary_graph (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    let domain := interior D
    ∀ hc : IsCompact (closure domain), ∀ p ∈ frontier D,
    ∃ chart : SmoothCoordinateChart M, ∃ r > (0 : ℝ), p ∈ chart.chart.source ∧ chart.chart p = 0 ∧
      closedBall (0 : SpatialPoint) r ⊆ chart.chart.target ∧
      (∀ x ∈ chart.chart.source, x ∈ domain ↔ 0 < chart.chart x 0) ∧
      (chart.chart.symm '' openUpperHalfBall 0 0 r ⊆ domain) ∧
      (∀ i j : SpatialIndex, ¬(i = 0 ↔ j = 0) → ∀ y ∈ closedBall (0 : SpatialPoint) r,
        y 0 = 0 → (chart.metricInCoordinates data y)⁻¹ i j = 0) ∧
      ∃ inverse : SpatialPoint → M, ∃ hinverse : Measurable inverse,
      EqOn inverse chart.chart.symm (closedBall (0 : SpatialPoint) r) ∧
      ∃ measureBound : ℝ≥0∞, measureBound ≠ ⊤ ∧
      Measure.map inverse (volume.restrict (closedBall (0 : SpatialPoint) r)) ≤ measureBound • data.volume ∧
      ∃ graph : IntrinsicH1 data domain hc →L[ℝ] H1amb (openUpperHalfBall 0 0 r),
        (∀ u, graph u ∈ H01 (openUpperHalfBall 0 0 r)) ∧
        (∀ u, (graph u 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 0 (r / 4))]
          (IntrinsicH1.valueMap data hc u : M → ℝ) ∘ chart.chart.symm) ∧
        ∃ K ≥ (0 : ℝ), ∀ (u : IntrinsicH1 data domain hc) (F : M → ℝ),
          ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 F domain →
          (F =ᵐ[data.volume.restrict domain] IntrinsicH1.valueMap data hc u) →
          ∀ V G : ℝ, 0 ≤ V → 0 ≤ G → (∀ x ∈ domain, |F x| ≤ V) →
          (∀ x ∈ domain, data.tangentNorm x (data.gradient F x) ≤ G) →
          ∀ᵐ y ∂volume.restrict (openUpperHalfBall 0 0 r),
            ‖vectorOfClasses (fun i => graph u i.succ) y‖ ≤ K * (V + G) := by
  intro D domain hc p hp
  obtain ⟨chart,r,hr,hs,center,target,side,mixed,cut,hsmooth,hsupp,hsource,_,hone,range,
    inverse,hinverse,heq,measureBound,hfinite,dominated,graph,generators,zeroTrace,_⟩ :=
    prepared_two_end_localized_H01_map seed data c b r₁ r₂ rate geometry R T hR hT largeR largeT hc p hp
  let U := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) r
  have subset : U ⊆ closedBall (0 : SpatialPoint) r := fun _ hy => ball_subset_closedBall hy.1
  have inside (y : SpatialPoint) (hy : y ∈ U) : chart.chart.symm y ∈ domain := by
    have htarget := target (subset hy)
    apply (side _ (chart.chart.map_target htarget)).mpr
    rw [chart.chart.right_inv htarget]
    exact hy.2
  have domU : Measure.map inverse (volume.restrict U) ≤ measureBound • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume subset) hinverse).trans dominated
  have values (u : IntrinsicH1 data domain hc) :
      (graph u 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 0 (r / 4))]
        (IntrinsicH1.valueMap data hc u : M → ℝ) ∘ chart.chart.symm := by
    exact inner_graph_value_ae data hc chart r (r / 4) (by linarith) target cut hsmooth hsupp hsource
      (fun y hy => hone y (ball_subset_closedBall hy)) graph generators inverse hinverse heq
      measureBound hfinite dominated u
  obtain ⟨K,hK,estimate⟩ := exists_localized_C1_graph_gradient_bound data hc domain isOpen_interior chart
    (fun x _ => geometry.interior x) U (isOpen_openUpperHalfBall 0 0 r) (closedBall (0 : SpatialPoint) r)
    (isCompact_closedBall _ _) ⟨0,mem_closedBall_self hr.le⟩ subset target inside cut hsmooth hsupp
    hsource range graph (fun u => H01_le_W12 _ (zeroTrace u)) generators inverse hinverse
    (fun y hy => heq (subset hy)) measureBound hfinite domU
  exact ⟨chart,r,hr,hs,center,target,side,Set.image_subset_iff.mpr inside,mixed,inverse,hinverse,heq,
    measureBound,hfinite,dominated,graph,zeroTrace,values,K,hK,estimate⟩
end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
