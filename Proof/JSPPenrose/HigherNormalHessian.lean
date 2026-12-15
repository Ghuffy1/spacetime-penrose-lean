module

public import JSPPenrose.HigherNormalRecovery
public import JSPPenrose.NormalFourthDerivative

/-!
The expanded divergence equation isolates the pure normal Hessian.
Smooth one-sided coefficients then propagate any finite weak order from
the source, gradient, and other Hessian entries to that remaining entry.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.HigherNormalRecovery

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NeumannReflection JSPPenrose.WeakNormalRecovery
open JSPPenrose.NormalFourthDerivative

/-- The pure normal Hessian gains every weak order already known for
all the other terms of the actual divergence equation. -/
theorem normal_hessian_regular_of_expanded_equation
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius) (order : ℕ)
    (principal : TensorField)
    (hprincipal : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ principal (closedUpperHalfSpace normal) point)
    (hpositive : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      0 < principal point normal normal)
    (source : L2D (openUpperHalfBall normal base radius))
    (gradient : SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (hessian : SpatialIndex → SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (hsource : HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) order source)
    (hgradient : ∀ direction,
      HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) order (gradient direction))
    (hhessian : ∀ first second, (first, second) ≠ (normal, normal) →
      HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) order (hessian first second))
    (hequation : ∀ᵐ point ∂(volume.restrict (openUpperHalfBall normal base radius)),
      source point + ∑ row, ∑ column,
        (withinPartial normal column (fun other => principal other row column) point *
          gradient row point + principal point row column * hessian column row point) = 0) :
    Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius)
      order (hessian normal normal)) := by
  classical
  let region := openUpperHalfBall normal base radius
  let compact := closedBall base radius ∩ closedUpperHalfSpace normal
  let principalEntry (row column : SpatialIndex) (point : SpatialPoint) := principal point row column
  let coefficientDerivative (row column : SpatialIndex) :=
    withinPartial normal column (principalEntry row column)
  let weights : NormalRecoveryTerm normal → SpatialPoint → ℝ
    | Sum.inl _ => fun _ => -1
    | Sum.inr (Sum.inl pair) => fun point => -coefficientDerivative pair.1 pair.2 point
    | Sum.inr (Sum.inr pair) => fun point => -principalEntry pair.val.1 pair.val.2 point
  have hentry (row column : SpatialIndex) (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ (principalEntry row column) (closedUpperHalfSpace normal) point :=
    (tensorEntryMap row column).contDiff.contDiffAt.comp_contDiffWithinAt point
      (hprincipal point hpoint)
  have hcoefficientDerivative (row column : SpatialIndex) (point : SpatialPoint)
      (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ (coefficientDerivative row column)
        (closedUpperHalfSpace normal) point :=
    ((hentry row column point hpoint).fderivWithin_right
      (uniqueDiffOn_closedUpperHalfSpace normal) (m := ∞) (by simp) hpoint.2).clm_apply
        contDiffWithinAt_const
  have hweights (index : NormalRecoveryTerm normal) (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ (weights index) (closedUpperHalfSpace normal) point := by
    rcases index with sourceIndex | pair | pair
    · exact contDiffWithinAt_const
    · exact (hcoefficientDerivative pair.1 pair.2 point hpoint).neg
    · exact (hentry pair.val.1 pair.val.2 point hpoint).neg
  let terms := recoveryTerms normal source gradient hessian
  have hterms (index : NormalRecoveryTerm normal) :
      HasIteratedWeakDerivOn region order (terms index) := by
    rcases index with sourceIndex | pair | pair
    · exact hsource
    · exact hgradient pair.1
    · exact hhessian pair.val.2 pair.val.1 (by
        intro hpair
        apply pair.property
        have hfirst := congrArg Prod.fst hpair
        have hsecond := congrArg Prod.snd hpair
        exact Prod.ext hsecond hfirst)
  have hidentity : (fun point => principalEntry normal normal point * hessian normal normal point)
      =ᵐ[volume.restrict region] fun point => ∑ index, weights index point * terms index point :=
    recovery_identity_of_expanded_equation normal principalEntry coefficientDerivative weights
      source gradient hessian rfl (fun _ => EventuallyEq.rfl) (fun _ => EventuallyEq.rfl)
      hequation
  exact hasIteratedWeakDerivOn_of_weighted_sum normal base hbase radius hradius order
    (principalEntry normal normal) (hentry normal normal)
    (fun point hpoint => (hpositive point hpoint).ne') weights hweights
    (hessian normal normal) terms hterms hidentity

end

end JSPPenrose.HigherNormalRecovery
