module

public import JSPPenrose.HigherNormalHessian

/-!
At every finite order, tangential regularity and the actual scalar
elliptic equation recover the full derivative family. The pure normal
Hessian is obtained from the equation after all other Hessian entries
have been identified by uniqueness of weak derivatives.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.HigherNormalRecovery

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NeumannReflection JSPPenrose.NormalFourthDerivative

/-- H^(k+1) for the tangential first derivatives, H^k for the source and
all first derivatives, and the true elliptic equation imply full H^(k+2). -/
theorem full_regular_of_tangential_regular_and_equation
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius) (order : ℕ)
    (principal : TensorField)
    (hprincipal : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ principal (closedUpperHalfSpace normal) point)
    (hpositive : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      0 < principal point normal normal)
    (function source : L2D (openUpperHalfBall normal base radius))
    (gradient : SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (hessian : SpatialIndex → SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (hgradient : ∀ direction, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction function (gradient direction))
    (hhessian : ∀ first second, HasWeakDerivOn (openUpperHalfBall normal base radius)
      first (gradient second) (hessian first second))
    (hsource : HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) order source)
    (hlower : ∀ direction, HasIteratedWeakDerivOn (openUpperHalfBall normal base radius)
      order (gradient direction))
    (htangential : ∀ direction, direction ≠ normal →
      HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) (order + 1) (gradient direction))
    (hequation : ∀ᵐ point ∂(volume.restrict (openUpperHalfBall normal base radius)),
      source point + ∑ row, ∑ column,
        (withinPartial normal column (fun other => principal other row column) point *
          gradient row point + principal point row column * hessian column row point) = 0) :
    Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius)
      (order + 2) function) := by
  classical
  let region := openUpperHalfBall normal base radius
  have hopen : IsOpen region := isOpen_openUpperHalfBall normal base radius
  have hsymmetric := BoundaryH3.weak_hessian_symmetric_on_open hopen function gradient hessian
    hgradient hhessian
  have htangentHessian (first second : SpatialIndex) (hsecond : second ≠ normal) :
      HasIteratedWeakDerivOn region order (hessian first second) := by
    let higher := htangential second hsecond
    have hequal : higher.D [first] = hessian first second :=
      weakDerivOn_unique_of_isOpen hopen first
        (higher.hasWeakDerivOn_D_singleton first) (hhessian first second)
    exact (higher.deriv first).congr hequal
  have hother (first second : SpatialIndex) (hpair : (first, second) ≠ (normal, normal)) :
      HasIteratedWeakDerivOn region order (hessian first second) := by
    by_cases hsecond : second = normal
    · have hfirst : first ≠ normal := by
        intro hfirst
        exact hpair (Prod.ext hfirst hsecond)
      exact (htangentHessian second first hfirst).congr (hsymmetric second first)
    · exact htangentHessian first second hsecond
  obtain ⟨hnormal⟩ := normal_hessian_regular_of_expanded_equation normal base hbase radius hradius
    order principal hprincipal hpositive source gradient hessian hsource hlower hother hequation
  have hfullHessian (first second : SpatialIndex) :
      HasIteratedWeakDerivOn region order (hessian first second) := by
    by_cases hpair : (first, second) = (normal, normal)
    · have hfirst : first = normal := congrArg Prod.fst hpair
      have hsecond : second = normal := congrArg Prod.snd hpair
      subst first
      subst second
      exact hnormal
    · exact hother first second hpair
  let gradientRegularity (second : SpatialIndex) :
      HasIteratedWeakDerivOn region (order + 1) (gradient second) :=
    HasIteratedWeakDerivOn.ofDeriv (fun first => hhessian first second)
      (fun first => hfullHessian first second)
  exact ⟨HasIteratedWeakDerivOn.ofDeriv hgradient gradientRegularity⟩

end

end JSPPenrose.HigherNormalRecovery
