module

public import JSPPenrose.LinearHolderHessian
public import JSPPenrose.FiniteHolderExponent

/-!
A local regularity step retains the actual differentiated weak equations.
The same scalar gains C2 regularity with a common Holder exponent, and its
first partials have genuine W12 graphs on the selected smaller ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology NNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open WeakRegularizedSource

theorem exists_holder_linear_derivative_step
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
    ∃ radius' > (0 : ℝ), radius' < radius ∧
      (∀ point ∈ closedBall center radius', ContDiffAt ℝ 2 scalar point) ∧
      ∃ exponent' : ℝ≥0, 0 < exponent' ∧ exponent' ≤ 1 ∧
        (∀ direction : SpatialIndex, ∃ constant : ℝ≥0,
          HolderOnWith constant exponent' (gradient (partialD direction scalar))
            (closedBall center radius')) ∧
        ∃ derivativeGraph : SpatialIndex → H1amb (ball center radius'),
          (∀ direction, derivativeGraph direction ∈ W12 (ball center radius') ∧
            (derivativeGraph direction 0 : SpatialPoint → ℝ)
              =ᵐ[volume.restrict (ball center radius')] partialD direction scalar) ∧
          ∃ derivativeForcing derivativeFlux :
              SpatialIndex → Lp SpatialPoint 2 (volume.restrict (ball center radius')),
            ∀ direction,
              (derivativeForcing direction : SpatialPoint → SpatialPoint)
                =ᵐ[volume.restrict (ball center radius')]
                  linearDifferentiatedForcing coefficient source scalar direction ∧
              (derivativeFlux direction : SpatialPoint → SpatialPoint)
                =ᵐ[volume.restrict (ball center radius')] (fun point =>
                  coefficient point
                    (vectorOfClasses (fun index => derivativeGraph direction index.succ) point) -
                      derivativeForcing direction point) ∧
              ∀ test : H01 (ball center radius'),
                inner ℝ (derivativeFlux direction)
                  (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0 := by
  classical
  obtain ⟨neighborhood, hopen, hcenter, hsubset, hC2, hrows⟩ :=
    exists_holder_hessian_neighborhood_of_C1_linear_divergence center radius hradius
      scalar hscalar graph hgraph hvalue coefficient source hcoefficient hsource hsymmetric
      hpositive flux forcing hforcing hflux hweak coefficientConstant sourceConstant
      exponent hexponent hcoefficientHolder hsourceHolder
  obtain ⟨holderRadius, hholderRadius, hholderSubset, exponent', hexponent',
      hexponentOne, hrowHolder⟩ :=
    JSPPenrose.exists_common_holder_exponent_ball
      (fun direction => gradient (partialD direction scalar))
      neighborhood hopen center hcenter hrows
  let radius' := min holderRadius (radius / 4)
  have hradius' : 0 < radius' := lt_min hholderRadius (by positivity)
  have hholderBound : radius' ≤ holderRadius := min_le_left _ _
  have hsmaller : radius' < radius :=
    (min_le_right holderRadius (radius / 4)).trans_lt (by linarith)
  have hclosedNeighborhood : closedBall center radius' ⊆ neighborhood :=
    (closedBall_subset_closedBall hholderBound).trans hholderSubset
  have hclosedParent : closedBall center radius' ⊆ closedBall center radius :=
    closedBall_subset_closedBall hsmaller.le
  have hballParent : ball center radius' ⊆ ball center radius :=
    ball_subset_ball hsmaller.le
  have hscalarOn : ContDiffOn ℝ 1 scalar (ball center radius) :=
    fun point hp => (hscalar point (ball_subset_closedBall hp)).contDiffWithinAt
  obtain ⟨hessian, hhessian, _, _⟩ :=
    exists_weak_hessian_of_C1_linear_divergence center radius radius' hradius' hsmaller
      scalar hscalarOn graph hgraph hvalue coefficient source hcoefficient hsource hsymmetric
      hpositive flux forcing hforcing hflux hweak
  have hcontinuous : ContinuousOn coefficient (closedBall center radius) :=
    fun point hp => (hcoefficient point hp).continuousAt.continuousWithinAt
  obtain ⟨coefficientBound, hbound⟩ :=
    (isCompact_closedBall center radius).exists_bound_of_continuousOn hcontinuous
  have hnonnegative (point : SpatialPoint) (hp : point ∈ ball center radius)
      (vector : SpatialPoint) : 0 * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector := by
    by_cases hzero : vector = 0
    · simp [hzero]
    · simpa only [zero_mul] using (hpositive point (ball_subset_closedBall hp) vector hzero).le
  obtain ⟨restrictedGraph, restrictedFlux, restrictedForcing, hrestrictedGraph,
      hrestrictedValues, hrestrictedForcing, _, _, hrestrictedFlux, hrestrictedWeak⟩ :=
    exists_restricted_elliptic_equation isOpen_ball.measurableSet isOpen_ball.measurableSet
      hballParent graph hgraph coefficient flux forcing 0 coefficientBound
      ((ae_restrict_mem isOpen_ball.measurableSet).mono fun point hp =>
        hnonnegative point hp)
      ((ae_restrict_mem isOpen_ball.measurableSet).mono fun point hp =>
        hbound point (ball_subset_closedBall hp)) hflux hweak
  have hrestrictedValue : (restrictedGraph 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball center radius')] scalar :=
    (hrestrictedValues 0).trans
      (ae_restrict_of_ae_restrict_of_subset hballParent hvalue)
  have hforcingValue : restrictedForcing
      =ᵐ[volume.restrict (ball center radius')] source :=
    hrestrictedForcing.trans
      (ae_restrict_of_ae_restrict_of_subset hballParent hforcing)
  have hfluxValue : restrictedFlux =ᵐ[volume.restrict (ball center radius')] fun point =>
      coefficient point (vectorOfClasses (fun index => restrictedGraph index.succ) point) -
        source point := by
    filter_upwards [hrestrictedFlux, hforcingValue] with point hfirst hsecond
    rw [hfirst, hsecond]
  obtain ⟨derivativeGraph, hderivativeGraph, derivativeForcing, derivativeFlux, hderivativeEquation⟩ :=
    exists_differentiated_linear_flux center radius' scalar
      (fun point hp => hscalar point (hclosedParent hp))
      restrictedGraph hrestrictedGraph hrestrictedValue coefficient source
      (fun point hp => hcoefficient point (hclosedParent hp))
      (fun point hp => hsource point (hclosedParent hp))
      hessian hhessian restrictedFlux hfluxValue hrestrictedWeak
  refine ⟨radius', hradius', hsmaller,
    (fun point hp => hC2.contDiffAt (hopen.mem_nhds (hclosedNeighborhood hp))),
    exponent', hexponent', hexponentOne, ?_, derivativeGraph, hderivativeGraph,
    derivativeForcing, derivativeFlux, hderivativeEquation⟩
  intro direction
  obtain ⟨constant, hconstant⟩ := hrowHolder direction
  exact ⟨constant, hconstant.mono (closedBall_subset_closedBall hholderBound)⟩

end

end JSPPenrose.NonlinearEvans
