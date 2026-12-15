module

public import JSPPenrose.BoundarySemilinearBootstrap
public import EllipticPdes.Regularity.MulIterated

/-!
Smooth one-sided coefficients preserve every finite L2 weak derivative
order on a half-ball. Their projected representatives are used only as
bounded multipliers for one derivative at a time. All repeated derivatives
remain the original upper-side jets.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.HalfBallHigherEmbedding

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

private theorem projection_partial_eq
    (normal direction : SpatialIndex) (base : SpatialPoint)
    (radius : ℝ) (hradius : 0 ≤ radius) (weight : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ openUpperHalfBall normal base radius) :
    partialD direction (weight ∘ upperHalfBallProjection normal base radius hradius) point =
      withinPartial normal direction weight point := by
  have hequal : weight ∘ upperHalfBallProjection normal base radius hradius
      =ᶠ[𝓝 point] weight := by
    filter_upwards [(isOpen_openUpperHalfBall normal base radius).mem_nhds hpoint]
      with other hother
    change weight (upperHalfBallProjection normal base radius hradius other) = weight other
    rw [upperHalfBallProjection_eq_self normal base radius hradius
      ⟨ball_subset_closedBall hother.1, by
        change 0 ≤ other normal
        exact (show 0 < other normal from hother.2).le⟩]
  have hpartial := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ =>
    derivative (EuclideanSpace.single direction 1)) hequal.fderiv_eq
  rw [withinPartial_eq_partialDerivative normal direction weight hpoint.2]
  exact hpartial

/-- Multiplication by a smooth coefficient on the closed upper half-ball
preserves any finite weak derivative order of a genuine L2 class. -/
theorem hasIteratedWeakDerivOn_mul_smooth_halfBall
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius) (order : ℕ)
    (weight : SpatialPoint → ℝ)
    (hweight : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ weight (closedUpperHalfSpace normal) point)
    (function product : L2D (openUpperHalfBall normal base radius))
    (derivatives : HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) order function)
    (hproduct : (product : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        fun point => weight point * function point) :
    Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) order product) := by
  classical
  induction order generalizing weight function product with
  | zero => exact ⟨HasIteratedWeakDerivOn.zero product⟩
  | succ order ih =>
    let upper := openUpperHalfBall normal base radius
    let compact := closedBall base radius ∩ closedUpperHalfSpace normal
    let projection := upperHalfBallProjection normal base radius hradius
    let extension := weight ∘ projection
    have hweightOn : ContDiffOn ℝ 1 weight compact := fun point hpoint =>
      ((hweight point hpoint).of_le (by simp)).mono inter_subset_right
    obtain ⟨constant, bound, _hbound, hextensionLip, hextensionBound⟩ :=
      BoundaryH3.exists_bounds_comp_upperHalfBallProjection normal base hbase radius hradius
        weight hweightOn
    have hextensionMeas : Measurable extension := hextensionLip.continuous.measurable
    have hextensionAE : extension =ᵐ[volume.restrict upper] weight := by
      filter_upwards [ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
        with point hpoint
      change weight (upperHalfBallProjection normal base radius hradius point) = weight point
      rw [upperHalfBallProjection_eq_self normal base radius hradius
        ⟨ball_subset_closedBall hpoint.1, by
          change 0 ≤ point normal
          exact (show 0 < point normal from hpoint.2).le⟩]
    have hpartial (direction : SpatialIndex) :
        partialD direction extension =ᵐ[volume.restrict upper]
          withinPartial normal direction weight := by
      filter_upwards [ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
        with point hpoint
      exact projection_partial_eq normal direction base radius hradius weight hpoint
    have hweightDerivative (direction : SpatialIndex) :
        ∀ point ∈ compact, ContDiffWithinAt ℝ ∞ (withinPartial normal direction weight)
          (closedUpperHalfSpace normal) point := by
      intro point hpoint
      exact ((hweight point hpoint).fderivWithin_right
        (uniqueDiffOn_closedUpperHalfSpace normal) (m := ∞) (by simp) hpoint.2).clm_apply
          contDiffWithinAt_const
    have hderivativeOn (direction : SpatialIndex) :
        ContDiffOn ℝ 1 (withinPartial normal direction weight) compact :=
      fun point hpoint => ((hweightDerivative direction point hpoint).of_le
        (by simp)).mono inter_subset_right
    have hderivativeExtension (direction : SpatialIndex) :=
      BoundaryH3.exists_bounds_comp_upperHalfBallProjection normal base hbase radius hradius
        (withinPartial normal direction weight) (hderivativeOn direction)
    choose derivativeConstant derivativeBound _hderivativeBound hderivativeLip hderivativeBounded
      using hderivativeExtension
    let derivativeExtension (direction : SpatialIndex) :=
      withinPartial normal direction weight ∘ projection
    have hderivativeAE (direction : SpatialIndex) :
        derivativeExtension direction =ᵐ[volume.restrict upper]
          withinPartial normal direction weight := by
      filter_upwards [ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
        with point hpoint
      change withinPartial normal direction weight
        (upperHalfBallProjection normal base radius hradius point) =
        withinPartial normal direction weight point
      rw [upperHalfBallProjection_eq_self normal base radius hradius
        ⟨ball_subset_closedBall hpoint.1, by
          change 0 ≤ point normal
          exact (show 0 < point normal from hpoint.2).le⟩]
    let firstTerm (direction : SpatialIndex) : L2D upper :=
      mulCoeffL (hderivativeLip direction).continuous.measurable
        (ae_restrict_of_ae (Eventually.of_forall (hderivativeBounded direction))) function
    let secondTerm (direction : SpatialIndex) : L2D upper :=
      mulCoeffL hextensionMeas
        (ae_restrict_of_ae (Eventually.of_forall hextensionBound)) (derivatives.D [direction])
    let productDerivative (direction : SpatialIndex) := firstTerm direction + secondTerm direction
    have hfirstTerm (direction : SpatialIndex) :
        (firstTerm direction : SpatialPoint → ℝ) =ᵐ[volume.restrict upper]
          fun point => withinPartial normal direction weight point * function point := by
      filter_upwards [mulCoeffL_coeFn (hderivativeLip direction).continuous.measurable
        (ae_restrict_of_ae (Eventually.of_forall (hderivativeBounded direction))) function,
        hderivativeAE direction] with point hpoint hderivative
      change firstTerm direction point = _
      rw [hpoint]
      change derivativeExtension direction point * function point = _
      rw [hderivative]
    have hsecondTerm (direction : SpatialIndex) :
        (secondTerm direction : SpatialPoint → ℝ) =ᵐ[volume.restrict upper]
          fun point => weight point * derivatives.D [direction] point := by
      filter_upwards [mulCoeffL_coeFn hextensionMeas
        (ae_restrict_of_ae (Eventually.of_forall hextensionBound)) (derivatives.D [direction]),
        hextensionAE] with point hpoint hextension
      change secondTerm direction point = _
      rw [hpoint, hextension]
    have hproductRep : (product : SpatialPoint → ℝ) =ᵐ[volume.restrict upper]
        fun point => extension point * function point := by
      filter_upwards [hproduct, hextensionAE] with point hpoint hextension
      rw [hpoint, hextension]
    have hproductDerivativeRep (direction : SpatialIndex) :
        (productDerivative direction : SpatialPoint → ℝ) =ᵐ[volume.restrict upper]
          fun point => partialD direction extension point * function point +
            extension point * derivatives.D [direction] point := by
      filter_upwards [Lp.coeFn_add (firstTerm direction) (secondTerm direction),
        hfirstTerm direction, hsecondTerm direction, hpartial direction, hextensionAE]
        with point hadd hfirst hsecond hpartialPoint hextension
      change (firstTerm direction + secondTerm direction) point = _
      rw [hadd, Pi.add_apply, hfirst, hsecond, hpartialPoint, hextension]
    have hproductWeak (direction : SpatialIndex) :
        HasWeakDerivOn upper direction product (productDerivative direction) := by
      have hpair := BoundaryH3.weakBddPair_of_lipschitz direction hextensionLip
        ⟨bound, Eventually.of_forall hextensionBound⟩
      obtain ⟨partialBound, hpartialBound⟩ := hpair.bdd_deriv
      exact HasWeakDerivOn.mul_isWkInfty_left direction
        (derivatives.hasWeakDerivOn_D_singleton direction)
        hextensionMeas hpair.measurable_deriv hpair.hasWeakPartial
        (Eventually.of_forall hextensionBound) hpartialBound
        product hproductRep (productDerivative direction) (hproductDerivativeRep direction)
    have hproductHigher (direction : SpatialIndex) :
        Nonempty (HasIteratedWeakDerivOn upper order (productDerivative direction)) := by
      obtain ⟨hfirst⟩ := ih (withinPartial normal direction weight)
        (hweightDerivative direction) function (firstTerm direction)
        (derivatives.mono (Nat.le_succ order)) (hfirstTerm direction)
      obtain ⟨hsecond⟩ := ih weight hweight (derivatives.D [direction]) (secondTerm direction)
        (derivatives.deriv direction) (hsecondTerm direction)
      exact ⟨hfirst.add hsecond⟩
    let higher (direction : SpatialIndex) :
        HasIteratedWeakDerivOn upper order (productDerivative direction) :=
      Classical.choice (hproductHigher direction)
    exact ⟨HasIteratedWeakDerivOn.ofDeriv hproductWeak higher⟩

end

end JSPPenrose.HalfBallHigherEmbedding
