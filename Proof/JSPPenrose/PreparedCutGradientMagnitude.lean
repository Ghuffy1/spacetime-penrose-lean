module

public import JSPPenrose.IntrinsicLocalGradientMagnitude
public import JSPPenrose.CoordinateRepresentativeAE
public import JSPPenrose.CoordinateRepresentativeNeighborhood
public import JSPPenrose.LocalEllipticRestriction

/-! Identifying the physical and completed gradients on an open cut of a second-countable manifold. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance preparedCutGradientMeasurableSpace : MeasurableSpace M := borel M
local instance preparedCutGradientBorelSpace : BorelSpace M := ⟨rfl⟩

private theorem exists_local_representative_gradient_identity
    (data : SmoothInitialData M) {domain : Set M} (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain)) (function : IntrinsicH1 data domain hcompact)
    (representative : M → ℝ)
    (hC1 : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 representative domain)
    (hvalue : representative =ᵐ[data.volume.restrict domain] valueMap data hcompact function)
    (center : M) (hcenter : center ∈ domain) (hinterior : (𝓡∂ 3).IsInteriorPoint center) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ center ∈ neighborhood ∧ neighborhood ⊆ domain ∧
      (gradientMagnitude data hcompact function : M → ℝ) =ᵐ[data.volume.restrict neighborhood]
        (fun point => data.tangentNorm point (data.gradient representative point)) := by
  let chart := interiorSmoothCoordinateChart center
  let base := chart.chart center
  have hcenterSource : center ∈ chart.chart.source := mem_interiorSmoothCoordinateChart_source hinterior
  have hchartInterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point :=
    fun point hpoint => interiorEuclideanChart_source_subset_interior center hpoint
  obtain ⟨outerRadius, houterRadius, houterTarget, inverse, hinverse, hinverseEq,
      measureBound, hmeasureBound, hdomination, outerGraph, houterGraph, _hclasses, houterValue,
      _hweak, _constant, _hconstant, _hbound⟩ :=
    exists_interior_local_coordinate_map data hcompact center hinterior
  have hdomainNear : chart.chart.symm ⁻¹' domain ∈ 𝓝 base :=
    chart.chart.tendsto_symm hcenterSource (hopen.mem_nhds hcenter)
  obtain ⟨radius, hradius, hclosed⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds base houterRadius) hdomainNear)
  have hsubset : ball base radius ⊆ ball base outerRadius :=
    fun _ hp => (hclosed (ball_subset_closedBall hp)).1
  have htarget : closedBall base radius ⊆ chart.chart.target :=
    fun _ hp => houterTarget (ball_subset_closedBall (hclosed hp).1)
  have hinside : ∀ point ∈ ball base radius, chart.chart.symm point ∈ domain :=
    fun _ hp => (hclosed (ball_subset_closedBall hp)).2
  let graphMap := (localGraphRestriction isOpen_ball.measurableSet (ball base radius)).comp outerGraph
  have hgraph : ∀ value, graphMap value ∈ W12 (ball base radius) :=
    fun value => localGraphRestriction_mem_W12 isOpen_ball.measurableSet isOpen_ball.measurableSet
      hsubset (outerGraph value) (houterGraph value)
  have hgraphValue : ∀ value, (graphMap value 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] (valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm := by
    intro value
    exact (localGraphRestriction_ae isOpen_ball.measurableSet isOpen_ball.measurableSet hsubset
      (outerGraph value) 0).trans (ae_restrict_of_ae_restrict_of_subset hsubset (houterValue value))
  have hinverseSmall : EqOn inverse chart.chart.symm (ball base radius) :=
    fun point hp => hinverseEq point (hsubset hp)
  have hmeasureSmall : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume hsubset) hinverse).trans hdomination
  obtain ⟨localMagnitude, _hcontinuous, hequality, hformula⟩ := exists_local_gradientMagnitude_identity
    data hcompact chart base radius hradius htarget inverse hinverse hinverseSmall
    measureBound hmeasureBound hmeasureSmall graphMap hgraph hgraphValue
  let scalar := representative ∘ chart.chart.symm
  have hscalar : ContDiffOn ℝ 1 scalar (ball base radius) := by
    intro point hp
    have hpoint := hinside point hp
    have houter := (hC1 _ hpoint).contMDiffAt (hopen.mem_nhds hpoint)
    have hinner := (chart.inverse_smooth point (htarget (ball_subset_closedBall hp))).contMDiffAt
      (chart.chart.open_target.mem_nhds (htarget (ball_subset_closedBall hp)))
    exact (houter.comp point (hinner.of_le (by simp))).contDiffAt.contDiffWithinAt
  have hpulled := chart.intrinsic_ae_eq_in_coordinates data hchartInterior hopen.measurableSet
    isOpen_ball.measurableSet (ball_subset_closedBall.trans htarget) hinside hvalue
  have hscalarValue : (graphMap function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] scalar := (hgraphValue function).trans hpulled.symm
  have hpartials := coordinate_partials_eq_of_mem_W12 isOpen_ball (graphMap function)
    (hgraph function) scalar hscalar hscalarValue
  have hgradient : (coordinateGradientMap (ball base radius) (graphMap function) : SpatialPoint → SpatialPoint)
      =ᵐ[volume.restrict (ball base radius)] gradient scalar := by
    filter_upwards [coordinateGradientMap_ae _ _, ae_all_iff.mpr hpartials]
      with point hvector hpartial
    rw [hvector]
    ext direction
    exact (hpartial direction).trans (gradient_coordinate_apply _ _ direction).symm
  have hpullback := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hmeasureSmall
    (gradientMagnitude data hcompact function)
  rw [hequality function] at hpullback
  have hcoordinateIdentity :
      (fun point => data.tangentNorm (chart.chart.symm point)
        (data.gradient representative (chart.chart.symm point))) =ᵐ[volume.restrict (ball base radius)]
        (gradientMagnitude data hcompact function : M → ℝ) ∘ chart.chart.symm := by
    filter_upwards [hpullback, hformula function, hgradient, ae_restrict_mem isOpen_ball.measurableSet]
      with point hpull hformulaPoint hgradientPoint hp
    rw [hinverseSmall hp] at hpull
    simp only [Function.comp_apply]
    rw [← hpull, hformulaPoint, hgradientPoint]
    unfold RegularizedNorm.metricValue
    rw [← chart.gradientNorm_sq_eq_coordinate_inner_at data representative
      (htarget (ball_subset_closedBall hp))
      (((hC1 _ (hinside point hp)).contMDiffAt (hopen.mem_nhds (hinside point hp))).mdifferentiableAt (by norm_num)),
      zero_pow two_ne_zero, add_zero, Real.sqrt_sq (data.tangentNorm_nonneg _ _)]
  let neighborhood := chart.representativeNeighborhood (ball base radius)
  have hneighborhood : IsOpen neighborhood := chart.isOpen_representativeNeighborhood isOpen_ball
  have hmember : center ∈ neighborhood := ⟨hcenterSource, mem_ball_self hradius⟩
  have hneighborhoodInside : neighborhood ⊆ domain := by
    intro point hp
    simpa only [chart.chart.left_inv hp.1] using hinside (chart.chart point) hp.2
  have htransferred := chart.representative_ae_on_intrinsic_neighborhood data hchartInterior isOpen_ball
    (gradientMagnitude data hcompact function : M → ℝ)
    (fun point => data.tangentNorm (chart.chart.symm point)
      (data.gradient representative (chart.chart.symm point))) hcoordinateIdentity
  refine ⟨neighborhood, hneighborhood, hmember, hneighborhoodInside, ?_⟩
  filter_upwards [htransferred, ae_restrict_mem hneighborhood.measurableSet] with point hequal hp
  dsimp only [Function.comp_apply] at hequal
  rw [chart.chart.left_inv hp.1] at hequal
  exact hequal.symm

theorem gradientMagnitude_eq_on_second_countable_cut [SecondCountableTopology M]
    (data : SmoothInitialData M)
    {domain : Set M} (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain)) (function : IntrinsicH1 data domain hcompact)
    (representative : M → ℝ)
    (hC1 : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 representative domain)
    (hvalue : representative =ᵐ[data.volume.restrict domain] valueMap data hcompact function)
    (hinterior : ∀ point ∈ domain, (𝓡∂ 3).IsInteriorPoint point) :
    (gradientMagnitude data hcompact function : M → ℝ) =ᵐ[data.volume.restrict domain]
      (fun point => data.tangentNorm point (data.gradient representative point)) := by
  classical
  have hlocal : ∀ point : domain, ∃ neighborhood : Set M,
      IsOpen neighborhood ∧ point.val ∈ neighborhood ∧ neighborhood ⊆ domain ∧
      (gradientMagnitude data hcompact function : M → ℝ) =ᵐ[data.volume.restrict neighborhood]
        (fun other => data.tangentNorm other (data.gradient representative other)) := by
    intro point
    exact exists_local_representative_gradient_identity data hopen hcompact function representative
      hC1 hvalue point.val point.property (hinterior point.val point.property)
  choose neighborhood hneighborhood hmember hinside hidentity using hlocal
  obtain ⟨cover, hcountable, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable neighborhood hneighborhood
  have hall : (⋃ point : domain, neighborhood point) = domain := by
    apply Subset.antisymm
    · exact iUnion_subset hinside
    · intro point hp
      exact mem_iUnion.mpr ⟨⟨point, hp⟩, hmember ⟨point, hp⟩⟩
  have hcovered : (⋃ point ∈ cover, neighborhood point) = domain := hcover.trans hall
  have hglobal := (ae_eq_restrict_biUnion_iff neighborhood hcountable
    (gradientMagnitude data hcompact function : M → ℝ)
    (fun point => data.tangentNorm point (data.gradient representative point))).mpr
      (fun point _ => hidentity point)
  simpa only [hcovered] using hglobal


/-- The smooth energy generators vanish in a neighborhood of every point off the
open cut. This property makes the completed gradient vanish there almost everywhere. -/
theorem gradientMagnitude_zero_off_open_cut (data : SmoothInitialData M)
    {domain : Set M} (ho : IsOpen domain) (hc : IsCompact (closure domain))
    (u : IntrinsicH1 data domain hc) :
    ∀ᵐ p ∂data.volume, p ∉ domain → gradientMagnitude data hc u p = 0 := by
  let restrict : Lp ℝ 2 data.volume →L[ℝ] Lp ℝ 2 (data.volume.restrict domainᶜ) :=
    Lp.LpToLpOfMeasureLeSMul (show (1 : ℝ≥0∞) ≠ ⊤ by norm_num)
      (show data.volume.restrict domainᶜ ≤ (1 : ℝ≥0∞) • data.volume by
        simpa only [one_smul] using Measure.restrict_le_self)
  have hrestrict (v : Lp ℝ 2 data.volume) :
      (restrict v : M → ℝ) =ᵐ[data.volume.restrict domainᶜ] v :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ v
  have hz : restrict (gradientMagnitude data hc u) = 0 := by
    refine UniformSpace.Completion.induction_on u
      (isClosed_eq (restrict.continuous.comp (gradientMagnitude_continuous data hc)) continuous_const) ?_
    intro w
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have gen : (gradientMagnitude data hc w : M → ℝ) =ᵐ[data.volume]
        fun p => data.tangentNorm p (data.gradient (EnergyGenerator.toSmooth data hc w) p) := by
      rw [gradientMagnitude_coe]
      exact EnergyGenerator.gradientSizeLp_ae data hc w
    filter_upwards [hrestrict (gradientMagnitude data hc w), ae_restrict_of_ae gen,
      ae_restrict_mem ho.measurableSet.compl] with p hres hgen hp
    change restrict (gradientMagnitude data hc w) p = 0
    rw [hres,hgen]
    have germ := generator_zero_near_artificial_boundary (EnergyGenerator.toSmooth data hc w) hp
    have grad : data.gradient (EnergyGenerator.toSmooth data hc w) p = 0 := by
      let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      rw [data.gradient_eq_of_eventuallyEq germ]
      unfold SmoothInitialData.gradient
      simp only [mvfderiv_zero, map_zero]
    rw [grad,data.tangentNorm_zero]
  have off : (gradientMagnitude data hc u : M → ℝ) =ᵐ[data.volume.restrict domainᶜ] (0 : M → ℝ) :=
    (hrestrict _).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hz)
  exact (ae_restrict_iff' ho.measurableSet.compl).mp off

theorem gradientMagnitude_le_on_cut [SecondCountableTopology M]
    (data : SmoothInitialData M) {domain : Set M} (ho : IsOpen domain) (hc : IsCompact (closure domain))
    (u : IntrinsicH1 data domain hc) (F : M → ℝ) (hF : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 F domain)
    (rep : F =ᵐ[data.volume.restrict domain] valueMap data hc u)
    (inside : ∀ p ∈ domain, (𝓡∂ 3).IsInteriorPoint p)
    (G : ℝ) (hG : 0 ≤ G) (slope : ∀ p ∈ domain, data.tangentNorm p (data.gradient F p) ≤ G) :
    ∀ᵐ p ∂data.volume, gradientMagnitude data hc u p ≤ G := by
  have identity := gradientMagnitude_eq_on_second_countable_cut data ho hc u F hF rep inside
  filter_upwards [(ae_restrict_iff' ho.measurableSet).mp identity,
    gradientMagnitude_zero_off_open_cut data ho hc u] with p interior outside
  by_cases hp : p ∈ domain
  · exact (interior hp).le.trans (slope p hp)
  · exact (outside hp).le.trans hG

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
