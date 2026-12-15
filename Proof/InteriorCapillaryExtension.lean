import CapillaryFirstGradient

/-! The weak boundary barrier extends every interior classical representative
continuously across both cut faces. The global Lipschitz estimate then needs
classical regularity only in the interior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.ChartComparison
open Set Filter Metric Manifold MeasureTheory CoupledWarp FixedProfileJet OuterAtlas ManifoldMixedGraph IntrinsicH1
open scoped Topology ContDiff Manifold NNReal Matrix.Norms.Elementwise RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
local instance extensionMeas : MeasurableSpace M := borel M
local instance extensionBorel : BorelSpace M := ⟨rfl⟩

private theorem continuous_zero_extension {X : Type*} [TopologicalSpace X]
    (D : Set X) (closed : IsClosed D) (F d : X → ℝ) (hf : ContinuousOn F (interior D))
    (hd : Continuous d) (face : ∀ x ∈ frontier D, d x = 0)
    (A : ℝ) (hA : 0 ≤ A) (control : ∀ x ∈ interior D, |F x| ≤ A*|d x|) :
    Continuous ((interior D).indicator F) := by
  classical
  let U := (interior D).indicator F
  have bound (x : X) : ‖U x‖ ≤ A*|d x| := by
    by_cases h : x ∈ interior D
    · simpa only [U,indicator_of_mem h,Real.norm_eq_abs] using control x h
    · simpa only [U,indicator_of_notMem h,norm_zero] using mul_nonneg hA (abs_nonneg _)
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hi : p ∈ interior D
  · apply ((hf p hi).continuousAt (isOpen_interior.mem_nhds hi)).congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds hi] with x hx using indicator_of_mem hx F
  · by_cases hp : p ∈ D
    · have zero := face p ⟨subset_closure hp,hi⟩
      change Tendsto U (𝓝 p) (𝓝 (U p))
      rw [show U p = 0 from indicator_of_notMem hi _]
      apply squeeze_zero_norm bound
      have tend : Tendsto (fun x => A*|d x|) (𝓝 p) (𝓝 (A*|d p|)) :=
        (show Continuous (fun x => A*|d x|) from continuous_const.mul hd.abs).continuousAt
      simpa only [zero,abs_zero,mul_zero] using tend
    · apply (show ContinuousAt (fun _ : X => (0:ℝ)) p from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [closed.isOpen_compl.mem_nhds hp] with x hx using indicator_of_notMem (fun h => hx (interior_subset h)) F

omit [T2Space M] in
private theorem capillary_germ {data : SmoothInitialData M} {D : Set M} {Z F G : M → ℝ} {n ν τ : ℝ}
    (original : ClassicalCapillaryFirstOn data D Z F n ν τ) (same : EqOn G F (interior D)) :
    ClassicalCapillaryFirstOn data D Z G n ν τ := by
  intro e
  obtain ⟨h,eq⟩ := original e
  refine ⟨h,?_⟩
  intro x hx hp
  let g := e.metricInCoordinates data
  let f := F ∘ e.chart.symm
  let u := G ∘ e.chart.symm
  have germ : u =ᶠ[𝓝 x] f := by
    filter_upwards [(e.chart.continuousAt_symm hx).preimage_mem_nhds (isOpen_interior.mem_nhds hp)] with y hy using same hy
  have first (i : SpatialIndex) := partialDerivative_congr germ i
  have firstGerm (i : SpatialIndex) : partialDerivative i u =ᶠ[𝓝 x] partialDerivative i f :=
    germ.eventuallyEq_nhds.mono (fun _ s => partialDerivative_congr s i)
  have grad : coordinateGradient g u x = coordinateGradient g f x := by
    funext i; simp only [coordinateGradient,first]
  have hess : coordinateHessian g u x = coordinateHessian g f x := by
    funext i j; simp only [coordinateHessian,first,partialDerivative_congr (firstGerm _)]
  have pair : WarpedGraph.gradientPairing g u u x = WarpedGraph.gradientPairing g f f x := by
    simp only [WarpedGraph.gradientPairing,first,grad]
  have weight : coordinateFluxWeight g (profileLapse n) h u x = coordinateFluxWeight g (profileLapse n) h f x := by
    simp only [coordinateFluxWeight,pair]
  have matrix : coordinateCoupledPrincipal g (profileLapse n) h u x = coordinateCoupledPrincipal g (profileLapse n) h f x := by
    simp only [coordinateCoupledPrincipal,pair,weight,grad]
  obtain ⟨regular,height,balance⟩ := eq x hx hp
  refine ⟨regular.congr_of_eventuallyEq germ,?_,?_⟩
  · change heightResidual _ (WarpedGraph.gradientPairing g u u x) _ = _
    rwa [pair]
  · change (∑ i : SpatialIndex, ∑ j : SpatialIndex, coordinateCoupledPrincipal g (profileLapse n) h u x i j *
        (e.tensorInCoordinates data x i j + coordinateFluxWeight g (profileLapse n) h u x * coordinateHessian g u x i j)) +
      ν*(∑ i : SpatialIndex, ∑ j : SpatialIndex, (g x)⁻¹ i j * coordinateHessian g u x i j) = τ*u x
    rwa [matrix,weight,hess,germ.eq_of_nhds]

theorem prepared_first_interior_classical_lipschitz (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ unique : UniqueMDiffOn (𝓡∂ 3) D,
    ∃ inside : closure (interior D) ⊆ D,
    ∀ (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z) (n τ : ℝ) (hn : 4 ≤ n), 0 < τ →
    ∃ (indices : Finset D) (charts : indices → SmoothCoordinateChart M), ∃ r ∈ Ioo (1/2:ℝ) 1,
    (∀ p ∈ D, ∃ i, p ∈ innerPatch (charts i)) ∧ ∃ L : ℝ≥0, ∀ ν > (0:ℝ),
      ∀ u : IntrinsicH1 data (interior D) hc, ∀ z : C(M,ℝ), EqOn z Z D →
      (∀ v : IntrinsicH1 data (interior D) hc,
        profileFluxFunctional data hc n (by linarith only [hn]) z z.continuous u v + ν*dirichletForm data hc u v +
          τ*inner ℝ (valueMap data hc u) (valueMap data hc v) =
          inner ℝ (profileSourceWithin data hc D unique inside n (by linarith only [hn]) Z hZ.contMDiffOn u) (valueMap data hc v)) →
      ∀ F : M → ℝ, (F =ᵐ[data.volume.restrict (interior D)] (valueMap data hc u : M → ℝ)) →
      ClassicalCapillaryFirstOn data D Z F n ν τ →
        let U := (interior D).indicator F
        Continuous U ∧ (∀ p ∈ frontier D, U p = 0) ∧
        (∀ i, LipschitzOnWith L (U ∘ fromExpanded (charts i)) (expandedCut (charts i) D r)) ∧
        ∀ p ∈ interior D, ∃ i, p ∈ innerPatch (charts i) ∧
          ‖fderiv ℝ (U ∘ fromExpanded (charts i)) (expanded (charts i) p)‖ ≤ L := by
  classical
  intro D
  obtain ⟨hc,unique,inside,atlas⟩ := prepared_first_uniform_viscous_lipschitz seed data c b r₁ r₂ rate geometry
    R T hR hT largeR largeT
  obtain ⟨_,_,_,d,hd,_,face,barrier⟩ := prepared_first_weak_boundary_estimate seed data c b r₁ r₂ rate geometry
    R T hR hT largeR largeT
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial geometry.first_exterior geometry.second_exterior
  let : data.volume.IsOpenPosMeasure := data.volume_isOpenPosMeasure
  refine ⟨hc,unique,inside,?_⟩
  intro Z hZ n τ hn hτ
  obtain ⟨C,hC,loads⟩ := capillary_load_of_weak_first data D hc unique inside Z hZ.contMDiffOn n τ (by linarith) hτ
  obtain ⟨indices,e,r,hr,_,cover,L,applyGradient⟩ := atlas Z hZ n τ C hn hτ hC
  obtain ⟨a,ha,k,hk,bounds⟩ := barrier Z hZ.contMDiffOn n τ hn hτ
  refine ⟨indices,e,r,hr,cover,L,?_⟩
  intro ν hν u z same weak F rep equation U
  have hF : ContinuousOn F (interior D) := by
    intro p hp
    let chart := interiorSmoothCoordinateChart p
    have src : p ∈ chart.chart.source := mem_interiorSmoothCoordinateChart_source (geometry.interior p)
    have back := chart.chart.left_inv src
    obtain ⟨height,pointwise⟩ := equation chart
    have regular := (pointwise (chart.chart p) (chart.chart.map_source src) (back.symm ▸ hp)).1
    apply (regular.continuousAt.comp (chart.chart.continuousAt src)).continuousWithinAt.congr_of_eventuallyEq
    · apply mem_nhdsWithin_of_mem_nhds
      filter_upwards [chart.chart.open_source.mem_nhds src] with q hq using congrArg F (chart.chart.left_inv hq).symm
    · exact congrArg F back.symm
  let H := fun p => (a/k)*|d p|
  have continuousH : Continuous H := continuous_const.mul hd.continuous.abs
  have upper := bounds ν hν u z same weak
  have hA := div_nonneg ha.le hk.le
  have ae : (fun p => min |F p| (H p)) =ᵐ[data.volume.restrict (interior D)] (fun p => |F p|) := by
    filter_upwards [rep,ae_restrict_of_ae upper,ae_restrict_mem isOpen_interior.measurableSet] with p equal limit mem
    exact min_eq_left (equal ▸ (limit mem).2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hA))
  have pointwise := Measure.eqOn_open_of_ae_eq ae isOpen_interior
    (continuous_min.comp_continuousOn (hF.abs.prodMk continuousH.continuousOn)) hF.abs
  have extend := continuous_zero_extension D compact.isClosed F d hF hd.continuous (fun p hp => (face p).mp hp)
    (a/k) hA (fun _ hp => min_eq_left_iff.mp (pointwise hp))
  have agree : EqOn U F (interior D) := fun _ hp => indicator_of_mem hp _
  have hrep : U =ᵐ[data.volume.restrict (interior D)] (valueMap data hc u : M → ℝ) := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,rep] with x hx equal using (agree hx).trans equal
  have classicalU := (loads ν hν.le u z weak U extend.continuousOn hrep).2 (capillary_germ equation agree)
  exact ⟨extend,applyGradient ν hν u z same weak U extend.continuousOn hrep classicalU⟩

end JSPPenrose.ChartComparison
#print axioms JSPPenrose.ChartComparison.prepared_first_interior_classical_lipschitz
