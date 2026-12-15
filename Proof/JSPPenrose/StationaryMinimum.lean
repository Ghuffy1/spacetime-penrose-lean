import JSPPenrose.IntrinsicStrongMaximum

/-! Strong minimum principle with a continuous potential. The chart argument adapts JSPPenrose.IntrinsicStrongMaximum and SurfaceStrongMaximum. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist
open SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

lemma zero_nearby (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (c : M → ℝ) (hc : Continuous c) (hc0 : ∀ z, 0 ≤ c z)
    (hn : ∀ z, 0 ≤ function z)
    (hsub : ∀ z ∈ (𝓡∂ 3).interior M, data.laplacian function z ≤ c z * function z)
    (point : M) (hpoint : (𝓡∂ 3).IsInteriorPoint point) (hz : function point = 0) :
    ∀ᶠ other in 𝓝 point, function other = 0 := by
  let coordinateChart := interiorSmoothCoordinateChart point
  let coordinate := coordinateChart.chart point
  have hsource : point ∈ coordinateChart.chart.source :=
    mem_interiorSmoothCoordinateChart_source hpoint
  have htarget : coordinate ∈ coordinateChart.chart.target :=
    coordinateChart.chart.map_source hsource
  obtain ⟨radius, hradius, hball⟩ := Metric.isOpen_iff.mp
    coordinateChart.chart.open_target coordinate htarget
  have hhalf : 0 < radius / 2 := by positivity
  have hclosed : closedBall coordinate (radius / 2) ⊆ coordinateChart.chart.target :=
    (closedBall_subset_ball (by linarith : radius / 2 < radius)).trans hball
  have hopen : ball coordinate (radius / 2) ⊆ coordinateChart.chart.target :=
    ball_subset_closedBall.trans hclosed
  obtain ⟨ellipticity, hpositive, traceBound, driftBound, helliptic, htrace, hdrift⟩ :=
    coordinateChart.exists_elliptic_bounds_on_compact data
      (closedBall coordinate (radius / 2)) (isCompact_closedBall _ _)
      ⟨coordinate, mem_closedBall_self hhalf.le⟩ hclosed
  have hfunction : ContDiffOn ℝ 2 (function ∘ coordinateChart.chart.symm)
      (ball coordinate (radius / 2)) := by
    intro other hother
    exact ((coordinateChart.scalar_contDiffAt function hsmooth (hopen hother)).of_le
      (by simp)).contDiffWithinAt
  let f := function ∘ coordinateChart.chart.symm
  let b := c ∘ coordinateChart.chart.symm
  have hb : ContinuousOn b (closedBall coordinate (radius / 2)) :=
    (hc.comp_continuousOn coordinateChart.chart.continuousOn_symm).mono hclosed
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).bddAbove_image hb
  have hx : f coordinate = 0 := by
    simp only [f,Function.comp_apply,coordinate,coordinateChart.chart.left_inv hsource,hz]
  have hoperator : ∀ other ∈ ball coordinate (radius / 2),
      Elliptic.nondivOperator (coordinatePrincipal (coordinateChart.metricInCoordinates data))
        (coordinateLaplacianDrift (coordinateChart.metricInCoordinates data)) b
        (fun z => -f z) other ≤ 0 := by
    intro other hother
    rw [Elliptic.nondivOperator_neg _ _ _ ((coordinateChart.scalar_contDiffAt function hsmooth
      (hopen hother)).of_le (by simp))]
    apply neg_nonpos.mpr
    have h := coordinateChart.laplacian_eq_ellipticOperator data function hsmooth (hopen hother)
    unfold Elliptic.nondivOperator at h ⊢
    rw [zero_mul,add_zero] at h
    rw [h]
    rw [add_comm, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (hsub _ (interiorEuclideanChart_source_subset_interior point
      (coordinateChart.chart.map_target (hopen hother))))
  have hconstant := Elliptic.nondivOperator.strong_maximum_principle
    isOpen_ball (convex_ball coordinate (radius / 2)).isPreconnected
    (helliptic.mono ball_subset_closedBall)
    (fun other hother => htrace other (ball_subset_closedBall hother))
    (fun other hother => hdrift other (ball_subset_closedBall hother))
    (u := fun z => -f z) (c := b) (C := C) (fun z _ => hc0 _) (fun z h => hC (mem_image_of_mem _ (ball_subset_closedBall h)))
    hfunction.neg hoperator (mem_ball_self hhalf)
    (fun z _ => by rw [hx,neg_zero]; exact neg_nonpos.mpr (hn _))
    (fun _ _ => by simp [hx])
  have hN := (coordinateChart.chart.continuousAt hsource).preimage_mem_nhds
    (ball_mem_nhds coordinate hhalf)
  filter_upwards [coordinateChart.chart.open_source.mem_nhds hsource,hN] with y hy hy'
  have h := hconstant (coordinateChart.chart y) hy'
  change -f _ = -f coordinate at h
  simpa only [hx,neg_zero,neg_eq_zero,f,Function.comp_apply,coordinateChart.chart.left_inv hy] using h

lemma zero_all [PreconnectedSpace M] (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (c : M → ℝ) (hc : Continuous c) (hc0 : ∀ z, 0 ≤ c z)
    (hn : ∀ z, 0 ≤ function z)
    (hsub : ∀ z ∈ (𝓡∂ 3).interior M, data.laplacian function z ≤ c z * function z)
    (point : M) (hpoint : (𝓡∂ 3).IsInteriorPoint point) (hz : function point = 0) :
    ∀ other, function other = 0 := by
  let level : Set M := (𝓡∂ 3).interior M ∩ {other | function other = 0}
  have hopen : IsOpen level := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hl := zero_nearby data function hsmooth c hc hc0 hn hsub y hy.1 hy.2
    exact inter_mem (((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).mem_nhds hy.1) hl
  have hclosed : IsClosed {other | function other = 0} :=
    isClosed_eq hsmooth.continuous continuous_const
  have hclosure : closure level ⊆ {other | function other = 0} :=
    closure_minimal inter_subset_right hclosed
  have hsubset : (𝓡∂ 3).interior M ⊆ level :=
    manifoldInterior_isPreconnected.subset_of_closure_inter_subset hopen
      ⟨point, hpoint, hpoint, hz⟩ (fun _ hother => ⟨hother.2, hclosure hother.1⟩)
  intro other
  apply hsmooth.continuous.continuousAt.continuousWithinAt.eq_const_of_mem_closure
    (show other ∈ closure ((𝓡∂ 3).interior M) from by
      rw [manifoldInterior_dense.closure_eq]
      trivial)
  exact fun candidate hcandidate => (hsubset hcandidate).2

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
