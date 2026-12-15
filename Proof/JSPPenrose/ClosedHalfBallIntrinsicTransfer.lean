import JSPPenrose.PreparedFirstClosedBoundaryRegularity

/-! Pull closed half-ball regularity across a cut face and identify the continuous field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace JSPPenrose.ChartComparison
open Bundle Set Filter MeasureTheory Manifold Metric FixedProfileJet OuterAtlas ManifoldMixedGraph IntrinsicH1
open EllipticPdes.Sobolev NeumannReflection ManifoldMixedGraph.ArtificialDirichlet
open scoped Topology Manifold ContDiff RealInnerProductSpace ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance closedPullbackMeas : MeasurableSpace M := borel M
local instance closedPullbackBorel : BorelSpace M := ⟨rfl⟩


theorem contMDiffWithinAt_two_of_closed_half_ball
    [SecondCountableTopology M] (data : SmoothInitialData M)
    (interiorPoints : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (D : Set M) (dense : closure (interior D) = D)
    (F v : M → ℝ) (cont : Continuous F) (rep : F =ᵐ[data.volume.restrict (interior D)] v)
    (p : M) (hp : p ∈ D)
    (e : SmoothCoordinateChart M) (source : p ∈ e.chart.source) (center : e.chart p = 0)
    (side : ∀ x ∈ e.chart.source, x ∈ interior D ↔ 0 < e.chart x 0)
    (a : ℝ) (ha : 0 < a) (scalar : SpatialPoint → ℝ)
    (reg : ContDiffOn ℝ 1 scalar (ball 0 a))
    (reg2 : ContDiffOn ℝ 2 scalar (closedBall 0 a ∩ closedUpperHalfSpace (0 : SpatialIndex)))
    (localAE : scalar =ᵐ[volume.restrict (openUpperHalfBall 0 0 a)] v ∘ e.chart.symm) :
    ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D p := by
  let : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  let U := e.representativeNeighborhood (ball (0 : SpatialPoint) a)
  have openU : IsOpen U := e.isOpen_representativeNeighborhood isOpen_ball
  have hpU : p ∈ U := by
    refine ⟨source,?_⟩
    change e.chart p ∈ ball (0 : SpatialPoint) a
    rw [center]
    exact mem_ball_self ha
  have smoothU : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 (scalar ∘ e.chart) U :=
    e.representative_contMDiffOn_intrinsic_neighborhood isOpen_ball 1 (by simp) scalar reg
  have region : e.representativeNeighborhood (openUpperHalfBall 0 0 a) = U ∩ interior D := by
    ext x
    constructor
    · rintro ⟨hs,hball,hpos⟩
      exact ⟨⟨hs,hball⟩,(side x hs).mpr hpos⟩
    · rintro ⟨⟨hs,hball⟩,hdom⟩
      exact ⟨hs,hball,(side x hs).mp hdom⟩
  have agrees : scalar ∘ e.chart =ᵐ[data.volume.restrict (U ∩ interior D)] v := by
    rw [← region]
    exact e.representative_ae_on_intrinsic_neighborhood data (fun x _ => interiorPoints x)
      (isOpen_openUpperHalfBall 0 0 a) _ scalar localAE
  have same := ContinuousRepresentativeGluing.eqOn_relative_overlap_of_interior_ae
    D (le_of_eq dense.symm) isOpen_univ openU v F (scalar ∘ e.chart)
    cont.continuousOn (smoothU.continuousOn.mono inter_subset_left) (by simpa only [univ_inter] using rep) agrees
  have agreeOnCut : EqOn F (scalar ∘ e.chart) (U ∩ D) := by simpa only [univ_inter] using same
  have near : U ∩ D ∈ 𝓝[D] p := inter_mem (mem_nhdsWithin_of_mem_nhds (openU.mem_nhds hpU)) self_mem_nhdsWithin

  have maps : MapsTo e.chart (U ∩ D) (closedBall 0 a ∩ closedUpperHalfSpace (0 : SpatialIndex)) := by
    rintro x ⟨⟨hx,hball⟩,hD⟩
    refine ⟨ball_subset_closedBall hball,?_⟩
    have cl : x ∈ closure (interior D) := by rwa [dense]
    haveI : NeBot (𝓝[interior D] x) := mem_closure_iff_nhdsWithin_neBot.mp cl
    have t : Tendsto (fun y => e.chart y 0) (𝓝[interior D] x) (𝓝 (e.chart x 0)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous.continuousAt.comp
        (e.chart.continuousAt hx)).continuousWithinAt
    change 0 ≤ e.chart x 0
    apply le_of_tendsto_of_tendsto tendsto_const_nhds t
    filter_upwards [mem_nhdsWithin_of_mem_nhds (e.chart.open_source.mem_nhds hx),
      self_mem_nhdsWithin] with y hy hi
    exact ((side y hy).mp hi).le
  have smoothCut : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 (scalar ∘ e.chart) (U ∩ D) :=
    reg2.contMDiffOn.comp ((e.chart_smooth.of_le (by simp)).mono (fun _ hx => hx.1.1)) maps
  exact ((smoothCut.congr agreeOnCut) p ⟨hpU,hp⟩).mono_of_mem_nhdsWithin near

end JSPPenrose.ChartComparison
