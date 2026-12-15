module

public import JSPPenrose.SmoothHalfBallMultiplier
public import EllipticPdes.Regularity.IteratedSum

/-!
The source in the first tangentially differentiated equation retains every
finite upper-side weak derivative order supplied by the source derivative,
first derivatives and Hessian of the original scalar. Coefficients are the
actual smooth upper-side derivatives.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.HigherTangentialSource

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NeumannReflection JSPPenrose.HalfBallHigherEmbedding

private theorem smooth_weighted_term
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius) (order : ℕ)
    (weight : SpatialPoint → ℝ)
    (hweight : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ weight (closedUpperHalfSpace normal) point)
    (function : L2D (openUpperHalfBall normal base radius))
    (derivatives : HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) order function) :
    ∃ product : L2D (openUpperHalfBall normal base radius),
      (product : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
          (fun point => weight point * function point) ∧
      Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) order product) := by
  have hweightOn : ContDiffOn ℝ 1 weight
      (closedBall base radius ∩ closedUpperHalfSpace normal) :=
    fun point hpoint => ((hweight point hpoint).of_le (by simp)).mono inter_subset_right
  obtain ⟨constant, bound, _hbound, hlipschitz, hbounded⟩ :=
    BoundaryH3.exists_bounds_comp_upperHalfBallProjection normal base hbase radius hradius
      weight hweightOn
  let product := mulCoeffL hlipschitz.continuous.measurable
    (ae_restrict_of_ae (Eventually.of_forall hbounded)) function
  have hproduct : (product : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        fun point => weight point * function point := by
    filter_upwards [mulCoeffL_coeFn hlipschitz.continuous.measurable
      (ae_restrict_of_ae (Eventually.of_forall hbounded)) function,
      ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
      with point hproduct hpoint
    change product point = _
    rw [hproduct]
    simp only [Function.comp_apply]
    rw [upperHalfBallProjection_eq_self normal base radius hradius
      ⟨ball_subset_closedBall hpoint.1, by
        change 0 ≤ point normal
        exact (show 0 < point normal from hpoint.2).le⟩]
  exact ⟨product, hproduct, hasIteratedWeakDerivOn_mul_smooth_halfBall normal base hbase
    radius hradius order weight hweight function product derivatives hproduct⟩

/-- This is the strong source obtained by differentiating the divergence
operator once. Every multiplier is differentiated only on the upper side. -/
theorem exists_first_tangential_source_regular
    (normal tangent : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius) (order : ℕ)
    (principal : TensorField)
    (hprincipal : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ principal (closedUpperHalfSpace normal) point)
    (sourceDerivative : L2D (openUpperHalfBall normal base radius))
    (gradient : SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (hessian : SpatialIndex → SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (hsource : HasIteratedWeakDerivOn (openUpperHalfBall normal base radius)
      order sourceDerivative)
    (hgradient : ∀ index, HasIteratedWeakDerivOn (openUpperHalfBall normal base radius)
      order (gradient index))
    (hhessian : ∀ first second, HasIteratedWeakDerivOn (openUpperHalfBall normal base radius)
      order (hessian first second)) :
    ∃ differentiatedSource : L2D (openUpperHalfBall normal base radius),
      (differentiatedSource : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] (fun point =>
          sourceDerivative point + ∑ row, ∑ column,
            (withinPartial normal column (withinPartial normal tangent
                (fun other => principal other row column)) point * gradient row point +
              withinPartial normal tangent (fun other => principal other row column) point *
                hessian column row point)) ∧
      Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius)
        order differentiatedSource) := by
  classical
  let region := openUpperHalfBall normal base radius
  let compact := closedBall base radius ∩ closedUpperHalfSpace normal
  let firstCoefficient (row column : SpatialIndex) :=
    withinPartial normal tangent (fun point => principal point row column)
  let secondCoefficient (row column : SpatialIndex) :=
    withinPartial normal column (firstCoefficient row column)
  have hfirst (row column : SpatialIndex) (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ (firstCoefficient row column) (closedUpperHalfSpace normal) point := by
    have hentry := (tensorEntryMap row column).contDiff.contDiffAt.comp_contDiffWithinAt point
      (hprincipal point hpoint)
    exact (hentry.fderivWithin_right (uniqueDiffOn_closedUpperHalfSpace normal)
      (m := ∞) (by simp) hpoint.2).clm_apply contDiffWithinAt_const
  have hsecond (row column : SpatialIndex) (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ (secondCoefficient row column) (closedUpperHalfSpace normal) point :=
    ((hfirst row column point hpoint).fderivWithin_right
      (uniqueDiffOn_closedUpperHalfSpace normal) (m := ∞) (by simp) hpoint.2).clm_apply
        contDiffWithinAt_const
  have htermFirst (row column : SpatialIndex) := smooth_weighted_term normal base hbase radius
    hradius order (secondCoefficient row column) (hsecond row column)
      (gradient row) (hgradient row)
  have htermSecond (row column : SpatialIndex) := smooth_weighted_term normal base hbase radius
    hradius order (firstCoefficient row column) (hfirst row column)
      (hessian column row) (hhessian column row)
  choose firstTerm hfirstTerm hfirstRegular using htermFirst
  choose secondTerm hsecondTerm hsecondRegular using htermSecond
  let term (row column : SpatialIndex) := firstTerm row column + secondTerm row column
  let differentiatedSource := sourceDerivative + ∑ row, ∑ column, term row column
  have htermRegular (row column : SpatialIndex) :
      HasIteratedWeakDerivOn region order (term row column) :=
    (Classical.choice (hfirstRegular row column)).add
      (Classical.choice (hsecondRegular row column))
  have hregular : HasIteratedWeakDerivOn region order differentiatedSource :=
    hsource.add (HasIteratedWeakDerivOn.sum fun row =>
      HasIteratedWeakDerivOn.sum fun column => htermRegular row column)
  have hterm (row column : SpatialIndex) : (term row column : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region] (fun point =>
        secondCoefficient row column point * gradient row point +
          firstCoefficient row column point * hessian column row point) := by
    filter_upwards [Lp.coeFn_add (firstTerm row column) (secondTerm row column),
      hfirstTerm row column, hsecondTerm row column] with point hadd hfirst hsecond
    change (firstTerm row column + secondTerm row column) point = _
    rw [hadd, Pi.add_apply, hfirst, hsecond]
  refine ⟨differentiatedSource, ?_, ⟨hregular⟩⟩
  change (differentiatedSource : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
    (fun point => sourceDerivative point + ∑ row, ∑ column,
      (secondCoefficient row column point * gradient row point +
        firstCoefficient row column point * hessian column row point))
  filter_upwards [Lp.coeFn_add sourceDerivative (∑ row, ∑ column, term row column),
    Lp.coeFn_fun_finsetSum Finset.univ (fun row => ∑ column, term row column),
    Filter.eventually_all.mpr (fun row => Lp.coeFn_fun_finsetSum Finset.univ (term row)),
    Filter.eventually_all.mpr (fun row => Filter.eventually_all.mpr (hterm row))]
    with point hadd houter hinner hterms
  have hout : ((∑ row, ∑ column, term row column) : L2D region) point =
      ∑ row, ((∑ column, term row column) : L2D region) point := houter
  have hin (row : SpatialIndex) : ((∑ column, term row column) : L2D region) point =
      ∑ column, term row column point := hinner row
  calc
    differentiatedSource point = sourceDerivative point +
        ((∑ row, ∑ column, term row column) : L2D region) point := hadd
    _ = sourceDerivative point + ∑ row, ((∑ column, term row column) : L2D region) point :=
      congrArg (fun value => sourceDerivative point + value) hout
    _ = sourceDerivative point + ∑ row, ∑ column, term row column point :=
      congrArg (fun value => sourceDerivative point + value)
        (Finset.sum_congr rfl (fun row _ => hin row))
    _ = sourceDerivative point + ∑ row, ∑ column,
        (secondCoefficient row column point * gradient row point +
          firstCoefficient row column point * hessian column row point) :=
      congrArg (fun value => sourceDerivative point + value)
        (Finset.sum_congr rfl (fun row _ =>
          Finset.sum_congr rfl (fun column _ => hterms row column)))

end

end JSPPenrose.HigherTangentialSource
