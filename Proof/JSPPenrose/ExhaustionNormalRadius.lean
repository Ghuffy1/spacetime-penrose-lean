import JSPPenrose.ExhaustionTraceBackground

/-! Choosing one small radius on which both elliptic estimates apply. -/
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


omit [T2Space M] in
theorem normal_radius (c : SmoothCoordinateChart M)
    (hc : (0:SpatialPoint) ∈ c.chart.target) (hg : c.metricInCoordinates data 0 = 1)
    {K : Set SpatialPoint} (hk : K ∈ 𝓝 (0:SpatialPoint))
    (e t : ℝ) (he : 0 < e) (ht : 0 < t) :
    ∃ R > (0:ℝ), R ≤ t ∧ R ≤ 1 ∧ ball (0:SpatialPoint) (3*R) ⊆ K ∧
      ∀ y ∈ ball (0:SpatialPoint) (3*R), ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖ < e := by
  have hn : Elliptic.matrixCLM (c.metricInCoordinates data 0)⁻¹ = 1 := by simp [hg,Elliptic.matrixCLM]
  have con : ContinuousAt (fun y => Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹) 0 :=
    RegularizedNorm.matrixOperatorMap.continuous.continuousAt.comp
      (contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data hc)
        (c.metricInCoordinates_posDef data hc).det_pos.ne').continuousAt
  have close : ∀ᶠ y in 𝓝 (0:SpatialPoint), ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖<e := by
    have h := con.tendsto.eventually (ball_mem_nhds (Elliptic.matrixCLM (c.metricInCoordinates data 0)⁻¹) he)
    simpa only [mem_ball,dist_eq_norm,hn] using h
  obtain ⟨q,hq,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hk close)
  let R := min (min t 1) (q/4)
  have hR : 0 < R := lt_min (lt_min ht zero_lt_one) (by positivity)
  have h : ball (0:SpatialPoint) (3*R) ⊆ ball 0 q :=
    ball_subset_ball (by linarith only [show R≤q/4 from min_le_right _ _,hq])
  refine ⟨R,hR,(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),(h.trans sub).trans inter_subset_left,?_⟩
  exact fun _ hy => (sub (h hy)).2

end JSPPenrose.FixedProfileJet.ExhaustionData
