module

public import JSPPenrose.IntrinsicJangNormalization
public import JSPPenrose.LinearAffineDivergence
public import JSPPenrose.WeakGradientGeometricExcess
public import JSPPenrose.CampanatoGradientHolder
public import JSPPenrose.UniformPrincipalSourceHolder
public import JSPPenrose.IntrinsicH1CoordinatePartials

/-!
The actual differentiated weak Jang equations give local Holder bounds
for every Hessian row of the same scalar. A single affine normalization
and geometric excess estimate supply one neighborhood and one exponent.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1200000
namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance jangHessianHolderMeasurableSpace : MeasurableSpace M := borel M
local instance jangHessianHolderBorelSpace : BorelSpace M := ⟨rfl⟩

private theorem affine_pullback_ae (linear : SpatialPoint ≃L[ℝ] SpatialPoint)
    (center : SpatialPoint) (region : Set SpatialPoint) {Y : Type*} {first second : SpatialPoint → Y}
    (hequal : first =ᵐ[volume.restrict (linearAffineHomeomorph linear center '' region)] second) :
    first ∘ linearAffineHomeomorph linear center =ᵐ[volume.restrict region]
      second ∘ linearAffineHomeomorph linear center := by
  refine ((linearAffineHomeomorph linear center).toMeasurableEquiv.measurableEmbedding.ae_map_iff
    (μ := volume.restrict region) (p := fun z => first z = second z)).mp ?_
  change first =ᵐ[(volume.restrict region).map (linearAffineHomeomorph linear center)] second
  rw [map_restrict_linearAffineHomeomorph]
  exact Measure.ae_smul_measure hequal _

private theorem restrict_affine_equation
    (linear : SpatialPoint ≃L[ℝ] SpatialPoint) (center : SpatialPoint)
    {domain region : Set SpatialPoint} (hdomain : MeasurableSet domain) (hregion : IsOpen region)
    (hsubset : linearAffineHomeomorph linear center '' region ⊆ domain)
    (graph : H1amb domain) (hgraph : graph ∈ W12 domain)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (flux forcing : Lp SpatialPoint 2 (volume.restrict domain))
    (hflux : flux =ᵐ[volume.restrict domain] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 domain,
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb domain) index.succ)) = 0) :
    ∃ transformed : H1amb region,
      ∃ transformedFlux transformedForcing : Lp SpatialPoint 2 (volume.restrict region),
        transformed ∈ W12 region ∧
        ((transformed 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
          (graph 0 : SpatialPoint → ℝ) ∘ linearAffineHomeomorph linear center) ∧
        (transformedForcing =ᵐ[volume.restrict region]
          fun point => linear.symm (forcing (linearAffineHomeomorph linear center point))) ∧
        (transformedFlux =ᵐ[volume.restrict region] (fun point =>
          linearAffineCoefficient linear center coefficient point
            (vectorOfClasses (fun index => transformed index.succ) point) - transformedForcing point)) ∧
        ∀ test : H01 region,
          inner ℝ transformedFlux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0 := by
  let image := linearAffineHomeomorph linear center '' region
  have himageOpen : IsOpen image := (linearAffineHomeomorph linear center).isOpenMap region hregion
  let restricted := localGraphRestriction hdomain image graph
  have hrestricted := localGraphRestriction_mem_W12 hdomain himageOpen.measurableSet hsubset graph hgraph
  have hcomponents := localGraphRestriction_ae hdomain himageOpen.measurableSet hsubset graph
  have hfluxMem := (Lp.memLp flux).mono_measure (Measure.restrict_mono hsubset le_rfl)
  have hforcingMem := (Lp.memLp forcing).mono_measure (Measure.restrict_mono hsubset le_rfl)
  let restrictedFlux := hfluxMem.toLp flux
  let restrictedForcing := hforcingMem.toLp forcing
  have haall : ∀ᵐ point ∂volume.restrict image, ∀ index : SpatialIndex,
      restricted index.succ point = graph index.succ point :=
    ae_all_iff.mpr fun index => hcomponents index.succ
  have hrestrictedFlux : restrictedFlux =ᵐ[volume.restrict image] fun point =>
      coefficient point (vectorOfClasses (fun index => restricted index.succ) point) -
        restrictedForcing point := by
    filter_upwards [hfluxMem.coeFn_toLp, hforcingMem.coeFn_toLp,
      ae_restrict_of_ae_restrict_of_subset hsubset hflux,
      ae_restrict_of_ae_restrict_of_subset hsubset (vectorOfClasses_ae (fun index => graph index.succ)),
      vectorOfClasses_ae (fun index => restricted index.succ),
      haall]
      with point hnewFlux hnewForcing hformula hold hnew hentries
    have hvector : vectorOfClasses (fun index => restricted index.succ) point =
        vectorOfClasses (fun index => graph index.succ) point := by
      rw [hnew, hold]
      ext index
      exact hentries index
    rw [hnewFlux, hnewForcing, hvector, hformula]
  have hrestrictedWeak : ∀ test : H01 image,
      inner ℝ restrictedFlux (vectorOfClasses (fun index => (test : H1amb image) index.succ)) = 0 := by
    apply vector_flux_equation_of_test_functions restrictedFlux
    intro test htest
    calc
      _ = ∫ point in image, inner ℝ (flux point) (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [hfluxMem.coeFn_toLp] with point hpoint
        rw [hpoint]
      _ = ∫ point in domain, inner ℝ (flux point) (gradient test point) := by
        have hzero (point : SpatialPoint) (hpoint : point ∉ image) :
            inner ℝ (flux point) (gradient test point) = 0 := by
          have hderivative := fderiv_of_notMem_tsupport ℝ (fun h => hpoint (htest.2.2 h))
          simp only [gradient, hderivative, map_zero, inner_zero_right]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
          setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun point hpoint => hzero point (fun h => hpoint (hsubset h)))]
      _ = 0 := vector_flux_test_identity flux hweak test (htest.mono hsubset)
  obtain ⟨transformed, newFlux, newForcing, hmem, hvalue, _, _, hforcing, hformula, hnewWeak⟩ :=
    exists_linear_affine_divergence_solution linear center region hregion restricted hrestricted
      coefficient restrictedFlux restrictedForcing hrestrictedFlux hrestrictedWeak
  refine ⟨transformed, newFlux, newForcing, hmem, ?_, ?_, hformula, hnewWeak⟩
  · exact hvalue.trans (affine_pullback_ae linear center region (hcomponents 0))
  · have hsource : restrictedForcing =ᵐ[volume.restrict image] forcing := hforcingMem.coeFn_toLp
    have hpulled : (restrictedForcing : SpatialPoint → SpatialPoint) ∘ linearAffineHomeomorph linear center
        =ᵐ[volume.restrict region] (forcing : SpatialPoint → SpatialPoint) ∘
          linearAffineHomeomorph linear center := by
      exact affine_pullback_ae linear center region hsource
    exact hforcing.trans (hpulled.mono fun point hpoint => congrArg linear.symm hpoint)

theorem exists_hessian_holder_neighborhood_of_completed_jang_gradient
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (htarget : closedBall center radius ⊆ chart.chart.target)
    (hinside : chart.chart.symm '' ball center radius ⊆ domain)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball center radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball center radius)) ≤ measureBound • data.volume)
    (localGraph : ManifoldMixedGraph.IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball center radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball center radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball center radius)]
        (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (function : ManifoldMixedGraph.IntrinsicH1 data domain hcompact)
    (viscosity parameter : ℝ) (hviscosity : 0 < viscosity)
    (hequation : ∀ test : ManifoldMixedGraph.IntrinsicH1 data domain hcompact,
      ManifoldMixedGraph.IntrinsicH1.jangFluxFunctional data hcompact function test +
          viscosity * ManifoldMixedGraph.IntrinsicH1.dirichletForm data hcompact function test +
          parameter * inner ℝ (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function)
            (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact test) =
        -inner ℝ (ManifoldMixedGraph.IntrinsicH1.jangTensorSource data hcompact function)
          (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact test))
    (scalar : SpatialPoint → ℝ) (hscalar : ContDiffOn ℝ 1 scalar (ball center radius))
    (hscalarAE : scalar =ᵐ[volume.restrict (ball center radius)] localGraph function 0)
    (gradientField : SpatialPoint → SpatialPoint) (constant exponent : ℝ≥0)
    (hexponent : 0 < exponent) (hexponentOne : exponent ≤ 1)
    (hgradient : HolderOnWith constant exponent gradientField (ball center radius))
    (hgradientAE : gradientField =ᵐ[volume.restrict (ball center radius)]
      ManifoldMixedGraph.coordinateGradientMap (ball center radius) (localGraph function)) :
    ∃ neighborhood : Set SpatialPoint, IsOpen neighborhood ∧ center ∈ neighborhood ∧
      neighborhood ⊆ ball center radius ∧ ContDiffOn ℝ 2 scalar neighborhood ∧
      ∃ rowExponent : ℝ≥0, 0 < rowExponent ∧ ∀ direction : SpatialIndex,
        ∃ rowConstant : ℝ≥0,
          HolderOnWith rowConstant rowExponent (gradient (partialD direction scalar)) neighborhood := by
  classical
  obtain ⟨innerRadius, hinnerRadius, hinnerOuter, bound, derivativeGraph, hderivative,
      forcing, flux, hequations, linear, normalizedRadius, hnormalizedRadius, _, _,
      hnormalized, hcoefficientHolder, hforcingHolder⟩ :=
    chart.exists_completed_jang_gradient_normalization data hcompact hinterior center hradius
      htarget hinside inverse hinverse hinverseEq measureBound hmeasureBound hdomination
      localGraph hgraph hvalue function viscosity parameter hviscosity hequation scalar hscalar
      hscalarAE gradientField constant exponent hexponent hexponentOne hgradient hgradientAE
  obtain ⟨middleRadius, hmiddleRadius, rfl⟩ : ∃ middleRadius : ℝ,
      0 < middleRadius ∧ normalizedRadius = 2 * middleRadius :=
    ⟨normalizedRadius / 2, half_pos hnormalizedRadius, by ring⟩
  let principal := fun point => chart.jangCoordinatePrincipal data viscosity point (gradientField point)
  let sourceField := fun direction point =>
    chart.jangCoordinateLinearizedForcing data viscosity parameter scalar direction point (gradientField point)
  let transform := linearAffineHomeomorph linear center
  let region := ball (0 : SpatialPoint) (2 * middleRadius)
  have himage : transform '' region ⊆ ball center innerRadius := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact (hnormalized point hpoint).1
  have htransformed (direction : SpatialIndex) :=
    restrict_affine_equation linear center isOpen_ball.measurableSet isOpen_ball himage
      (derivativeGraph direction) (hderivative direction).1 principal (flux direction)
      (forcing direction) (hequations direction).2.1 (hequations direction).2.2
  choose transformed transformedFlux transformedForcing htransformed htransformedValue
    htransformedForcing htransformedFlux htransformedWeak using htransformed
  have hpartials := ManifoldMixedGraph.coordinate_partials_eq_of_mem_W12 isOpen_ball
    (localGraph function) (hgraph function) scalar hscalar hscalarAE.symm
  have hvalues (direction : SpatialIndex) :
      (transformed direction 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
        (partialD direction scalar) ∘ transform := by
    have hactual : (derivativeGraph direction 0 : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball center innerRadius)] partialD direction scalar :=
      (hderivative direction).2.trans
        (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hinnerOuter.le) (hpartials direction))
    exact (htransformedValue direction).trans
      (affine_pullback_ae linear center region
        (ae_restrict_of_ae_restrict_of_subset himage hactual))
  let coefficient : TensorField := fun point =>
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).symm
      (linearAffineCoefficient linear center principal point)
  have hcoefficient (point : SpatialPoint) : Elliptic.matrixCLM (coefficient point) =
      linearAffineCoefficient linear center principal point :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).apply_symm_apply _
  let normalizedSource := fun direction => linearAffineVectorSource linear center (sourceField direction)
  have hforcingValue (direction : SpatialIndex) : transformedForcing direction
      =ᵐ[volume.restrict region] normalizedSource direction := by
    have hpulled : (forcing direction : SpatialPoint → SpatialPoint) ∘ transform
        =ᵐ[volume.restrict region] (sourceField direction) ∘ transform := by
      exact affine_pullback_ae linear center region
        (ae_restrict_of_ae_restrict_of_subset himage (hequations direction).1)
    exact (htransformedForcing direction).trans
      (hpulled.mono fun point hpoint => congrArg linear.symm hpoint)
  have hfluxValue (direction : SpatialIndex) : transformedFlux direction
      =ᵐ[volume.restrict region] fun point => Elliptic.matrixCLM (coefficient point)
        (vectorOfClasses (fun index => transformed direction index.succ) point) -
          transformedForcing direction point := by
    simpa only [hcoefficient] using htransformedFlux direction
  let coefficientConstant : ℝ≥0 := ‖(linear.symm : SpatialPoint →L[ℝ] SpatialPoint)‖₊ ^ 2 *
    bound * ‖(linear : SpatialPoint →L[ℝ] SpatialPoint)‖₊ ^ (exponent : ℝ)
  let forcingConstant : ℝ≥0 := ‖(linear.symm : SpatialPoint →L[ℝ] SpatialPoint)‖₊ *
    bound * ‖(linear : SpatialPoint →L[ℝ] SpatialPoint)‖₊ ^ (exponent : ℝ)
  have hmatrices : ∀ point ∈ region,
      (∀ row column, |coefficient point row column| ≤ (2 : ℝ)) ∧
      (∀ row column, |coefficient point row column - (1 : CovariantTensor) row column| ≤ (1 / 6 : ℝ)) ∧
      (∀ vector : SpatialPoint, (1 / 2 : ℝ) * ‖vector‖ ^ 2 ≤
        inner ℝ (Elliptic.matrixCLM (coefficient point) vector) vector) ∧
      ‖Elliptic.matrixCLM (coefficient point)‖ ≤ (2 : ℝ) ∧
      (Elliptic.matrixCLM (coefficient point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric := by
    intro point hpoint
    obtain ⟨_, hsymmetric, _, hcoercive, hnorm, hentries, hdifference⟩ := hnormalized point hpoint
    refine ⟨hentries, ?_, ?_, ?_, ?_⟩
    · intro row column
      exact hdifference row column
    · simpa only [hcoefficient] using hcoercive
    · simpa only [hcoefficient] using hnorm
    · simpa only [hcoefficient] using hsymmetric
  have hexcess := CompactFlatHessian.exists_uniform_weak_gradient_geometric_excess
    (0 : SpatialPoint) middleRadius hmiddleRadius
    transformed htransformed coefficient transformedFlux transformedForcing normalizedSource
    hforcingValue hfluxValue htransformedWeak
    (1 / 2) 2 coefficientConstant forcingConstant exponent (by norm_num) (by norm_num)
    coefficientConstant.coe_nonneg forcingConstant.coe_nonneg (by exact_mod_cast hexponent)
    hmatrices
    (by
      intro first hfirst second hsecond
      simpa only [hcoefficient, dist_eq_norm] using
        hcoefficientHolder.dist_le hfirst hsecond)
    (by
      intro direction first hfirst second hsecond
      simpa only [normalizedSource, dist_eq_norm] using
        (hforcingHolder direction).dist_le hfirst hsecond)
  obtain ⟨scale, hscale, hscaleSmall, rate, hrate, hrateSmall, holderExponent,
    hholderExponent, hpower, excessBound, hexcessBound, hexcess⟩ := hexcess
  let smallRegion := ball (0 : SpatialPoint) ((1 - scale) * middleRadius / 2)
  have hsmallPositive : 0 < (1 - scale) * middleRadius / 2 :=
    div_pos (mul_pos (sub_pos.mpr hscaleSmall) hmiddleRadius) (by norm_num)
  have hsmallSubset : smallRegion ⊆ region := by
    apply ball_subset_ball
    nlinarith [mul_pos hscale hmiddleRadius]
  let pulledConstant := Real.toNNReal
    (2 * (Real.sqrt ((scale ^ 3)⁻¹) * excessBound / (1 - rate)) /
      (scale * (1 - scale) * middleRadius) ^ holderExponent)
  let rowExponent := Real.toNNReal holderExponent
  have hrowRegular (direction : SpatialIndex) :
      ContDiffOn ℝ 1 ((partialD direction scalar) ∘ transform) smallRegion ∧
        HolderOnWith pulledConstant rowExponent
          (gradient ((partialD direction scalar) ∘ transform)) smallRegion := by
    have hpartialContinuous : ContinuousOn (partialD direction scalar) (ball center radius) :=
      (hscalar.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const
    have hcontinuous : ContinuousOn ((partialD direction scalar) ∘ transform) region :=
      hpartialContinuous.comp transform.continuous.continuousOn (by
        intro point hpoint
        exact (ball_subset_ball hinnerOuter.le) (himage ⟨point, hpoint, rfl⟩))
    exact Campanato.gradient_holder_of_graph_geometric_excess (0 : SpatialPoint)
      middleRadius scale rate excessBound holderExponent hmiddleRadius hscale hscaleSmall
      hrate hrateSmall hexcessBound hholderExponent hpower
      ((partialD direction scalar) ∘ transform) hcontinuous
      (transformed direction) (htransformed direction) (hvalues direction) (hexcess direction)
  let neighborhood := transform '' smallRegion
  have hneighborhood : IsOpen neighborhood := transform.isOpenMap _ isOpen_ball
  have hcenter : center ∈ neighborhood := by
    refine ⟨0, mem_ball_self hsmallPositive, ?_⟩
    simp only [transform, linearAffineHomeomorph_apply, map_zero, zero_add]
  have hsubset : neighborhood ⊆ ball center radius :=
    ((image_mono hsmallSubset).trans himage).trans (ball_subset_ball hinnerOuter.le)
  have hinverse : ContDiff ℝ 1 (transform.symm : SpatialPoint → SpatialPoint) := by
    change ContDiff ℝ 1 (fun point => linear.symm (point - center))
    exact linear.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hpartialsC1 (direction : SpatialIndex) : ContDiffOn ℝ 1 (partialD direction scalar) neighborhood := by
    have hcompose : ContDiffOn ℝ 1
        (((partialD direction scalar) ∘ transform) ∘ transform.symm) neighborhood :=
      (hrowRegular direction).1.comp hinverse.contDiffOn (by
        rintro _ ⟨point, hpoint, rfl⟩
        simpa only [transform.symm_apply_apply] using hpoint)
    apply hcompose.congr
    intro point _
    simp only [Function.comp_apply, transform.apply_symm_apply]
  have hderivative (point : SpatialPoint) : fderiv ℝ scalar point =
      gradCLM (fun direction => partialD direction scalar) point := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro direction
    rw [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    change fderiv ℝ scalar point (EuclideanSpace.single direction 1) =
      gradCLM (fun direction => partialD direction scalar) point (EuclideanSpace.single direction 1)
    simp only [gradCLM_apply_single, partialD]
  have hC2 : ContDiffOn ℝ 2 scalar neighborhood := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hneighborhood]
    refine ⟨(hscalar.differentiableOn (by norm_num)).mono hsubset, by simp, ?_⟩
    apply (contDiffOn_gradCLM hpartialsC1).congr
    intro point _
    exact hderivative point
  have hinverseDerivative (point : SpatialPoint) :
      HasFDerivAt (transform.symm : SpatialPoint → SpatialPoint)
        (linear.symm : SpatialPoint →L[ℝ] SpatialPoint) point := by
    change HasFDerivAt (fun other => linear.symm (other - center)) _ point
    exact ((linear.symm : SpatialPoint →L[ℝ] SpatialPoint).hasFDerivAt.comp point
      ((hasFDerivAt_id point).sub_const center)).congr_fderiv
        (ContinuousLinearMap.comp_id _)
  have hrowDerivative (direction : SpatialIndex) (point : SpatialPoint)
      (hpoint : point ∈ neighborhood) :
      fderiv ℝ (partialD direction scalar) point =
        (fderiv ℝ ((partialD direction scalar) ∘ transform) (transform.symm point)).comp
          (linear.symm : SpatialPoint →L[ℝ] SpatialPoint) := by
    have hinside : transform.symm point ∈ smallRegion := by
      rcases hpoint with ⟨value, hvalue, rfl⟩
      simpa only [transform.symm_apply_apply] using hvalue
    have hpulled := ((hrowRegular direction).1.contDiffAt
      (isOpen_ball.mem_nhds hinside)).differentiableAt (by norm_num : (1 : ℕ∞ω) ≠ 0)
    have hcompose := hpulled.hasFDerivAt.comp point (hinverseDerivative point)
    have hequal : ((partialD direction scalar) ∘ transform) ∘ transform.symm =
        partialD direction scalar := by
      funext value
      simp only [Function.comp_apply, transform.apply_symm_apply]
    rw [hequal] at hcompose
    exact hcompose.fderiv
  let inverseNorm := ‖(linear.symm : SpatialPoint →L[ℝ] SpatialPoint)‖₊
  let rowConstant := pulledConstant * inverseNorm ^ (rowExponent : ℝ) * inverseNorm
  have hrowExponent : 0 < rowExponent := Real.toNNReal_pos.mpr hholderExponent
  have hrowBound (direction : SpatialIndex) :
      ∀ first ∈ neighborhood, ∀ second ∈ neighborhood,
        dist (gradient (partialD direction scalar) first) (gradient (partialD direction scalar) second) ≤
          (rowConstant : ℝ) * dist first second ^ (rowExponent : ℝ) := by
    intro first hfirst second hsecond
    have hfirstInside : transform.symm first ∈ smallRegion := by
      rcases hfirst with ⟨value, hvalue, rfl⟩
      simpa only [transform.symm_apply_apply] using hvalue
    have hsecondInside : transform.symm second ∈ smallRegion := by
      rcases hsecond with ⟨value, hvalue, rfl⟩
      simpa only [transform.symm_apply_apply] using hvalue
    have hpulledBound :
        dist (gradient ((partialD direction scalar) ∘ transform) (transform.symm first))
            (gradient ((partialD direction scalar) ∘ transform) (transform.symm second)) ≤
          (pulledConstant : ℝ) *
            dist (transform.symm first) (transform.symm second) ^ (rowExponent : ℝ) :=
      (hrowRegular direction).2.dist_le hfirstInside hsecondInside
    have hinverseBound : dist (transform.symm first) (transform.symm second) ≤
        (inverseNorm : ℝ) * dist first second := by
      change dist (linear.symm (first - center)) (linear.symm (second - center)) ≤ _
      have hsub : (first - center) - (second - center) = first - second := by abel
      simpa only [dist_eq_norm, hsub] using!
        (linear.symm : SpatialPoint →L[ℝ] SpatialPoint).dist_le_opNorm
          (first - center) (second - center)
    have hpowerBound := Real.rpow_le_rpow dist_nonneg hinverseBound rowExponent.coe_nonneg
    calc
      dist (gradient (partialD direction scalar) first) (gradient (partialD direction scalar) second) =
          ‖fderiv ℝ (partialD direction scalar) first - fderiv ℝ (partialD direction scalar) second‖ := by
        rw [dist_eq_norm, CompactFlatHessian.norm_gradient_sub_eq_norm_fderiv_sub]
      _ = ‖(fderiv ℝ ((partialD direction scalar) ∘ transform) (transform.symm first) -
          fderiv ℝ ((partialD direction scalar) ∘ transform) (transform.symm second)).comp
            (linear.symm : SpatialPoint →L[ℝ] SpatialPoint)‖ := by
        rw [hrowDerivative direction first hfirst, hrowDerivative direction second hsecond,
          ← ContinuousLinearMap.sub_comp]
      _ ≤ ‖fderiv ℝ ((partialD direction scalar) ∘ transform) (transform.symm first) -
          fderiv ℝ ((partialD direction scalar) ∘ transform) (transform.symm second)‖ * (inverseNorm : ℝ) :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ = dist (gradient ((partialD direction scalar) ∘ transform) (transform.symm first))
          (gradient ((partialD direction scalar) ∘ transform) (transform.symm second)) * (inverseNorm : ℝ) := by
        rw [dist_eq_norm, CompactFlatHessian.norm_gradient_sub_eq_norm_fderiv_sub]
      _ ≤ ((pulledConstant : ℝ) *
          dist (transform.symm first) (transform.symm second) ^ (rowExponent : ℝ)) * (inverseNorm : ℝ) :=
        mul_le_mul_of_nonneg_right hpulledBound inverseNorm.coe_nonneg
      _ ≤ ((pulledConstant : ℝ) *
          ((inverseNorm : ℝ) * dist first second) ^ (rowExponent : ℝ)) * (inverseNorm : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpowerBound pulledConstant.coe_nonneg) inverseNorm.coe_nonneg
      _ = (rowConstant : ℝ) * dist first second ^ (rowExponent : ℝ) := by
        rw [Real.mul_rpow inverseNorm.coe_nonneg dist_nonneg]
        simp only [rowConstant, NNReal.coe_mul, NNReal.coe_rpow]
        ring
  refine ⟨neighborhood, hneighborhood, hcenter, hsubset, hC2, rowExponent, hrowExponent, ?_⟩
  intro direction
  refine ⟨rowConstant, ?_⟩
  simpa only [Real.toNNReal_coe] using
    (CompactFlatHessian.holderOnWith_of_real_distance_bound
      (rowConstant : ℝ) rowConstant.coe_nonneg rowExponent (hrowBound direction))

end

end JSPPenrose.SmoothCoordinateChart
