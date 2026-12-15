module

public import JSPPenrose.JointFluxHolder
public import JSPPenrose.LinearHolderWeakC1
public import JSPPenrose.LocalL2FluxEquation
public import JSPPenrose.CoordinateWeakSourceH1
public import EllipticPdes.Regularity.Local.WeakSolution

/-! The original smooth nonlinear divergence equation gives C2 of its C1 weak representative. -/

@[expose] public section

namespace JSPPenrose.VectorWeakChain

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff Topology NNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NonlinearEvans
open JSPPenrose.WeakRegularizedSource

theorem exists_C2_ball_of_joint_flux
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (scalar : SpatialPoint → ℝ) (hscalar : ContDiffOn ℝ 1 scalar (ball center radius))
    (hessian : SpatialIndex → SpatialIndex → L2D (ball center radius))
    (hpartial : ∀ direction, MemLp (partialD direction scalar) 2 (volume.restrict (ball center radius)))
    (hweakHessian : ∀ direction, HasWeakGradOn (ball center radius)
      (partialD direction scalar) (fun index => hessian direction index))
    (gradientConstant exponent : ℝ≥0) (hexponent : 0 < exponent) (hexponentOne : exponent ≤ 1)
    (hgradient : HolderOnWith gradientConstant exponent (gradient scalar) (ball center radius))
    (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (source : SpatialPoint × (ℝ × SpatialPoint) → ℝ)
    (hflux : ContDiffOn ℝ ∞ flux (ball center radius ×ˢ (univ : Set SpatialPoint)))
    (hsource : ContDiffOn ℝ ∞ source (ball center radius ×ˢ (univ : Set (ℝ × SpatialPoint))))
    (hsymmetric : ∀ point ∈ ball center radius,
      (jointFluxPrincipal flux scalar point : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hcoercive : ∀ point ∈ ball center radius, ∃ ellipticity > (0 : ℝ),
      ∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        inner ℝ (jointFluxPrincipal flux scalar point vector) vector)
    (hequation : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test →
      HasCompactSupport test → tsupport test ⊆ ball center radius →
      (∑ row : SpatialIndex, ∫ point, flux (point, gradient scalar point) row * partialD row test point) =
        ∫ point, source (point, (scalar point, gradient scalar point)) * test point) :
    ∃ innerRadius > (0 : ℝ), innerRadius < radius ∧
      ContDiffOn ℝ 2 scalar (ball center innerRadius) := by
  let region : Opens SpatialPoint := ⟨ball center radius, isOpen_ball⟩
  letI : IsFiniteMeasure (volume.restrict (ball center radius)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hcenter : center ∈ region := mem_ball_self hradius
  obtain ⟨innerRadius, hinner, hinnerOuter, hclosed, constant, hprincipalHolder, hforcingHolder⟩ :=
    exists_joint_flux_holder center radius hradius region hcenter scalar hscalar
      gradientConstant exponent hexponent hexponentOne hgradient flux source hflux hsource
  let small : Opens SpatialPoint := ⟨ball center innerRadius, isOpen_ball⟩
  have hsmall : (small : Set SpatialPoint) ⊆ region := ball_subset_closedBall.trans hclosed
  let principal := jointFluxPrincipal flux scalar
  let forcingField (direction : SpatialIndex) (point : SpatialPoint) :=
    -(jointFluxSpatial flux scalar direction point +
      source (point, (scalar point, gradient scalar point)) • spatialDirection direction)
  let rows (direction : SpatialIndex) : SpatialPoint → SpatialPoint →L[ℝ] ℝ :=
    gradCLM (fun index => hessian direction index)
  have hrows (direction : SpatialIndex) : EllipticPdes.HasWeakFDerivOn region
      (fun point => gradient scalar point direction) (rows direction) volume := by
    have h := (hasWeakGradOn_iff_hasWeakFDerivOn isOpen_ball
      (IntegrableOn.locallyIntegrableOn ((hpartial direction).integrable (by norm_num)))
      (fun index => IntegrableOn.locallyIntegrableOn
        ((Lp.memLp (hessian direction index)).integrable (by norm_num)))).mp
        (hweakHessian direction)
    simpa only [gradient_coordinate_apply, ← partialD_eq_partialDerivative, rows, region] using h
  have hgradientContinuous : ContinuousOn (gradient scalar) region :=
    hgradient.continuousOn hexponent
  let image := (fun point => (point, gradient scalar point)) '' closedBall center innerRadius
  have himageCompact : IsCompact image := (isCompact_closedBall center innerRadius).image_of_continuousOn
    (continuousOn_id.prodMk (hgradientContinuous.mono hclosed))
  have himageTarget : image ⊆ region ×ˢ (univ : Set SpatialPoint) := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact ⟨hclosed hpoint, mem_univ _⟩
  have hsourceContinuous : ContinuousOn
      (fun point => source (point, (scalar point, gradient scalar point))) region :=
    hsource.continuousOn.comp
      (continuousOn_id.prodMk (hscalar.continuousOn.prodMk hgradientContinuous))
      (fun point hpoint => ⟨hpoint, mem_univ _⟩)
  have hsourceLocal : LocallyIntegrableOn
      (fun point => source (point, (scalar point, gradient scalar point))) small volume :=
    (hsourceContinuous.mono hsmall).locallyIntegrableOn isOpen_ball.measurableSet
  have hlinear (direction : SpatialIndex) := linear_equation_of_joint_flux small scalar
    (hscalar.mono hsmall) rows (fun index => (hrows index).mono hsmall)
    ⟨region ×ˢ (univ : Set SpatialPoint), region.isOpen.prod isOpen_univ⟩ flux
      (hflux.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) image himageCompact himageTarget
      (fun point hpoint => ⟨point, ball_subset_closedBall hpoint, rfl⟩)
      (fun point => source (point, (scalar point, gradient scalar point))) hsourceLocal
      (fun test hsmooth hcompact hsupport => hequation test hsmooth hcompact (hsupport.trans hsmall)) direction
  have hscalarPartialContinuous (direction : SpatialIndex) :
      ContinuousOn (partialD direction scalar) (closedBall center innerRadius) :=
    ((hscalar.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const).mono hclosed
  have hvalueLp (direction : SpatialIndex) : MemLp (partialD direction scalar) 2 (volume.restrict small) :=
    (hpartial direction).mono_measure (Measure.restrict_mono hsmall le_rfl)
  have hsecondLp (direction index : SpatialIndex) : MemLp (hessian direction index) 2
      (volume.restrict small) :=
    (Lp.memLp (hessian direction index)).mono_measure (Measure.restrict_mono hsmall le_rfl)
  let derivativeGraph (direction : SpatialIndex) : H1amb small :=
    WithLp.toLp 2 (Fin.cons ((hvalueLp direction).toLp (partialD direction scalar))
      (fun index => (hsecondLp direction index).toLp (hessian direction index)))
  have hgraph (direction : SpatialIndex) : derivativeGraph direction ∈ W12 small :=
    EllipticPdes.Extension.mem_W12_of_hasWeakGradOn (hvalueLp direction)
      (fun index => hsecondLp direction index) ((hweakHessian direction).mono hsmall)
  have hgraphValue (direction : SpatialIndex) : (derivativeGraph direction 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict small] partialD direction scalar := (hvalueLp direction).coeFn_toLp
  have hgraphGradient (direction : SpatialIndex) :
      vectorOfClasses (fun index => derivativeGraph direction index.succ)
        =ᵐ[volume.restrict small] fun point =>
          WithLp.toLp 2 (fun index => rows direction point (spatialDirection index)) := by
    filter_upwards [vectorOfClasses_ae (fun index => derivativeGraph direction index.succ),
      ae_all_iff.mpr (fun index => (hsecondLp direction index).coeFn_toLp)] with point hvector hentries
    rw [hvector]
    ext index
    simpa only [derivativeGraph, PiLp.toLp_apply, Fin.cons_succ, rows,
      spatialDirection, gradCLM_apply_single] using hentries index
  have hprincipalContinuous := hprincipalHolder.continuousOn hexponent
  obtain ⟨principalBound, hprincipalBound⟩ :=
    (isCompact_closedBall center innerRadius).exists_bound_of_continuousOn hprincipalContinuous
  have hprincipalMeasurable : AEStronglyMeasurable principal (volume.restrict small) :=
    (hprincipalContinuous.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet
  have hpartialC1 (direction : SpatialIndex) : ContDiffOn ℝ 1 (partialD direction scalar) small := by
    have hforcingLp : MemLp (forcingField direction) 2 (volume.restrict small) :=
      memLp_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall _ _)
        ball_subset_closedBall ((hforcingHolder direction).continuousOn hexponent) 2
    let forcing := hforcingLp.toLp (forcingField direction)
    have hforcingAE : forcing =ᵐ[volume.restrict small] forcingField direction := hforcingLp.coeFn_toLp
    have hproduct : MemLp (fun point => principal point
        (vectorOfClasses (fun index => derivativeGraph direction index.succ) point)) 2 (volume.restrict small) := by
      apply (Lp.memLp (vectorOfClasses (fun index => derivativeGraph direction index.succ))).of_le_mul
        (c := principalBound) ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
          (hprincipalMeasurable.prodMk
            (Lp.memLp (vectorOfClasses (fun index => derivativeGraph direction index.succ))).aestronglyMeasurable))
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hpoint
      exact ((principal point).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hprincipalBound point (ball_subset_closedBall hpoint)) (norm_nonneg _))
    let linearFlux := (hproduct.sub (Lp.memLp forcing)).toLp
      (fun point => principal point (vectorOfClasses (fun index => derivativeGraph direction index.succ) point) -
        forcing point)
    have hlinearFlux : linearFlux =ᵐ[volume.restrict small] (fun point => principal point
        (vectorOfClasses (fun index => derivativeGraph direction index.succ) point) - forcing point) :=
      MemLp.coeFn_toLp _
    have htests : ∀ test : H01 (small : Set SpatialPoint), inner ℝ linearFlux
        (vectorOfClasses (fun index => (test : H1amb small) index.succ)) = 0 := by
      apply vector_flux_equation_of_whole_tests isOpen_ball.measurableSet linearFlux
        (fun point => principal point
          (WithLp.toLp 2 (fun index => rows direction point (spatialDirection index))) - forcingField direction point)
      · filter_upwards [hlinearFlux, hforcingAE, hgraphGradient direction] with point hfluxPoint hforcingPoint hgradientPoint
        rw [hfluxPoint, hforcingPoint, hgradientPoint]
      · intro test htest
        have h := hlinear direction test htest.1 htest.2.1 htest.2.2
        simpa only [principal, forcingField, sub_neg_eq_add, add_assoc] using h
    exact contDiffOn_one_of_holder_weak_divergence center innerRadius (partialD direction scalar)
      ((hscalarPartialContinuous direction).mono ball_subset_closedBall) (derivativeGraph direction)
      (hgraph direction) (hgraphValue direction) principal (forcingField direction) linearFlux forcing
      hforcingAE hlinearFlux htests (fun point hpoint => hsymmetric point (hsmall hpoint))
      (fun point hpoint => hcoercive point (hsmall hpoint)) constant constant exponent hexponent
      (hprincipalHolder.mono ball_subset_closedBall) ((hforcingHolder direction).mono ball_subset_closedBall)
  have hderivative (point : SpatialPoint) : fderiv ℝ scalar point =
      gradCLM (fun direction => partialD direction scalar) point := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro direction
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      gradCLM_apply_single, partialD, ContinuousLinearMap.coe_coe]
  refine ⟨innerRadius, hinner, hinnerOuter, ?_⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  refine ⟨(hscalar.mono hsmall).differentiableOn one_ne_zero, by simp, ?_⟩
  apply (contDiffOn_gradCLM hpartialC1).congr
  intro point _
  exact hderivative point

end

end JSPPenrose.VectorWeakChain
