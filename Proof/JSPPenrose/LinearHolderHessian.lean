module

public import JSPPenrose.LinearHolderWeakC2

/-!
The gradients of the actual first partial derivatives retain local Holder
bounds. The original scalar satisfies a C1 linear divergence equation, and
the genuine weak Hessian supplies the differentiated derivative graphs.
Each row has its own positive Holder exponent on one common neighborhood.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology NNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open WeakRegularizedSource

theorem exists_holder_hessian_neighborhood_of_C1_linear_divergence
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (scalar : SpatialPoint → ℝ)
    (hscalar : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 1 scalar point)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (hvalue : (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball center radius)] scalar)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (source : SpatialPoint → SpatialPoint)
    (hcoefficient : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 1 coefficient point)
    (hsource : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 1 source point)
    (hsymmetric : ∀ point ∈ closedBall center radius,
      (coefficient point : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ closedBall center radius, ∀ vector : SpatialPoint, vector ≠ 0 →
      0 < inner ℝ (coefficient point vector) vector)
    (flux forcing : Lp SpatialPoint 2 (volume.restrict (ball center radius)))
    (hforcing : forcing =ᵐ[volume.restrict (ball center radius)] source)
    (hflux : flux =ᵐ[volume.restrict (ball center radius)] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 (ball center radius),
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0)
    (coefficientConstant : ℝ≥0) (sourceConstant : SpatialIndex → ℝ≥0)
    (exponent : ℝ≥0) (hexponent : 0 < exponent)
    (hcoefficientHolder : HolderOnWith coefficientConstant exponent coefficient (ball center radius))
    (hsourceHolder : ∀ direction, HolderOnWith (sourceConstant direction) exponent
      (linearDifferentiatedForcing coefficient source scalar direction) (ball center radius)) :
    ∃ neighborhood : Set SpatialPoint, IsOpen neighborhood ∧ center ∈ neighborhood ∧
      neighborhood ⊆ ball center (radius / 2) ∧ ContDiffOn ℝ 2 scalar neighborhood ∧
      ∀ direction : SpatialIndex, ∃ constant rowExponent : ℝ≥0, 0 < rowExponent ∧
        HolderOnWith constant rowExponent (gradient (partialD direction scalar)) neighborhood := by
  classical
  let domain := ball center radius
  let smaller := ball center (radius / 2)
  let compact := closedBall center radius
  have hhalf : 0 < radius / 2 := half_pos hradius
  have hhalfLess : radius / 2 < radius := half_lt_self hradius
  have hsubset : smaller ⊆ domain := ball_subset_ball hhalfLess.le
  have hclosedSubset : closedBall center (radius / 2) ⊆ compact :=
    closedBall_subset_closedBall hhalfLess.le
  have hscalarOn : ContDiffOn ℝ 1 scalar domain :=
    fun point hpoint => (hscalar point (ball_subset_closedBall hpoint)).contDiffWithinAt
  have hcompact : IsCompact compact := isCompact_closedBall center radius
  have hcontinuous : ContinuousOn coefficient compact :=
    fun point hpoint => (hcoefficient point hpoint).continuousAt.continuousWithinAt
  obtain ⟨ellipticity, hellipticity, helliptic⟩ :=
    Elliptic.exists_uniformlyElliptic_on_compact coefficient compact hcompact
      ⟨center, mem_closedBall_self hradius.le⟩ hcontinuous hsymmetric hpositive
  obtain ⟨coefficientBound, hbound⟩ := hcompact.exists_bound_of_continuousOn hcontinuous
  obtain ⟨hessian, hhessian, _, _⟩ :=
    exists_weak_hessian_of_C1_linear_divergence center radius (radius / 2)
      hhalf hhalfLess scalar hscalarOn graph hgraph hvalue coefficient source
      hcoefficient hsource hsymmetric hpositive flux forcing hforcing hflux hweak
  obtain ⟨restrictedGraph, restrictedFlux, restrictedForcing, hrestrictedGraph,
      hrestrictedValues, hrestrictedForcing, _, _, hrestrictedFlux, hrestrictedWeak⟩ :=
    exists_restricted_elliptic_equation isOpen_ball.measurableSet isOpen_ball.measurableSet
      hsubset graph hgraph coefficient flux forcing ellipticity coefficientBound
      ((ae_restrict_mem isOpen_ball.measurableSet).mono fun point hpoint =>
        helliptic.coercive point (ball_subset_closedBall hpoint))
      ((ae_restrict_mem isOpen_ball.measurableSet).mono fun point hpoint =>
        hbound point (ball_subset_closedBall hpoint)) hflux hweak
  have hrestrictedValue : (restrictedGraph 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict smaller] scalar :=
    (hrestrictedValues 0).trans (ae_restrict_of_ae_restrict_of_subset hsubset hvalue)
  have hforcingValue : restrictedForcing =ᵐ[volume.restrict smaller] source :=
    hrestrictedForcing.trans (ae_restrict_of_ae_restrict_of_subset hsubset hforcing)
  have hfluxValue : restrictedFlux =ᵐ[volume.restrict smaller] fun point =>
      coefficient point (vectorOfClasses (fun index => restrictedGraph index.succ) point) -
        source point := by
    filter_upwards [hrestrictedFlux, hforcingValue] with point hfirst hsecond
    rw [hfirst, hsecond]
  obtain ⟨derivativeGraph, hderivativeGraph, derivativeForcing, derivativeFlux, hderivativeEquation⟩ :=
    exists_differentiated_linear_flux center (radius / 2) scalar
      (fun point hpoint => hscalar point (hclosedSubset hpoint))
      restrictedGraph hrestrictedGraph hrestrictedValue coefficient source
      (fun point hpoint => hcoefficient point (hclosedSubset hpoint))
      (fun point hpoint => hsource point (hclosedSubset hpoint))
      hessian hhessian restrictedFlux hfluxValue hrestrictedWeak
  have hlocal (direction : SpatialIndex) :
      ∃ neighborhood : Set SpatialPoint, IsOpen neighborhood ∧ center ∈ neighborhood ∧
        neighborhood ⊆ smaller ∧ ContDiffOn ℝ 1 (partialD direction scalar) neighborhood ∧
        ∃ constant rowExponent : ℝ≥0, 0 < rowExponent ∧
          HolderOnWith constant rowExponent (gradient (partialD direction scalar)) neighborhood := by
    have hpartialContinuous : ContinuousOn (partialD direction scalar) smaller :=
      ((hscalarOn.mono hsubset).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply
        continuousOn_const
    exact exists_holder_gradient_neighborhood_of_weak_divergence center (radius / 2) center
      (mem_ball_self hhalf) (partialD direction scalar) hpartialContinuous
      (derivativeGraph direction) (hderivativeGraph direction).1 (hderivativeGraph direction).2
      coefficient (linearDifferentiatedForcing coefficient source scalar direction)
      (derivativeFlux direction) (derivativeForcing direction)
      (hderivativeEquation direction).1 (hderivativeEquation direction).2.1
      (hderivativeEquation direction).2.2
      (fun point hpoint => hsymmetric point (ball_subset_closedBall (hsubset hpoint)))
      ellipticity hellipticity (helliptic.coercive center (mem_closedBall_self hradius.le))
      coefficientConstant (sourceConstant direction) exponent hexponent
      (hcoefficientHolder.mono hsubset) ((hsourceHolder direction).mono hsubset)
  choose neighborhoods hopen hcenter hregion hpartialC1 constants rowExponents
    hrowPositive hrowHolder using hlocal
  let neighborhood : Set SpatialPoint := smaller ∩ ⋂ direction : SpatialIndex, neighborhoods direction
  have hneighborhood : IsOpen neighborhood :=
    isOpen_ball.inter (isOpen_iInter_of_finite hopen)
  have hcenterNeighborhood : center ∈ neighborhood :=
    ⟨mem_ball_self hhalf, Set.mem_iInter.mpr hcenter⟩
  have hneighborhoodSmall : neighborhood ⊆ smaller := inter_subset_left
  have hneighborhoodRow (direction : SpatialIndex) : neighborhood ⊆ neighborhoods direction :=
    fun _ hpoint => Set.mem_iInter.mp hpoint.2 direction
  have hpartialsC1 (direction : SpatialIndex) :
      ContDiffOn ℝ 1 (partialD direction scalar) neighborhood :=
    (hpartialC1 direction).mono (hneighborhoodRow direction)
  have hderivative (point : SpatialPoint) : fderiv ℝ scalar point =
      gradCLM (fun direction => partialD direction scalar) point := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro direction
    simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    change fderiv ℝ scalar point (EuclideanSpace.single direction 1) =
      gradCLM (fun direction => partialD direction scalar) point (EuclideanSpace.single direction 1)
    simp only [gradCLM_apply_single, partialD]
  have hC2 : ContDiffOn ℝ 2 scalar neighborhood := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hneighborhood]
    refine ⟨(hscalarOn.mono (hneighborhoodSmall.trans hsubset)).differentiableOn
      (by norm_num), by simp, ?_⟩
    apply (contDiffOn_gradCLM hpartialsC1).congr
    intro point _
    exact hderivative point
  refine ⟨neighborhood, hneighborhood, hcenterNeighborhood, hneighborhoodSmall, hC2, ?_⟩
  intro direction
  exact ⟨constants direction, rowExponents direction, hrowPositive direction,
    (hrowHolder direction).mono (hneighborhoodRow direction)⟩

end

end JSPPenrose.NonlinearEvans
