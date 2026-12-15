module

public import JSPPenrose.TangentialBoundaryGainStep
public import JSPPenrose.SecondTangentialGradientMatch
public import JSPPenrose.WeakHopfC1
public import EllipticPdes.Regularity.IteratedRestrict

/-!
The initial step of the one-sided linear regularity induction comes from
local H2 for the full reflected Lipschitz operator. Every Hessian field
is produced by that estimate, restricted to an open inner ball, and
assembled with the genuine first weak derivatives. No classical
regularity of the solution is used.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff

namespace JSPPenrose.BoundaryHigherRegularity

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

/-- Canonical L2 restriction between balls. -/
def restrictBall (base : SpatialPoint) (outerRadius innerRadius : ℝ)
    (value : L2D (ball base outerRadius)) : L2D (ball base innerRadius) :=
  restrictL2 (Ω := ball base innerRadius) (extendL2 isOpen_ball.measurableSet value)

/-- The Lipschitz H2 estimate supplies actual second weak derivatives on
any strictly smaller ball, together with the restricted original equation. -/
theorem exists_inner_ball_H2
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (base : SpatialPoint) {radius outerRadius : ℝ} (hradii : radius < outerRadius)
    (solution : H1amb (ball base outerRadius)) (source : L2D (ball base outerRadius))
    (hsolution : IsLocalWeakSolution operator (ball base outerRadius) solution source) :
    ∃ hessian : SpatialIndex → SpatialIndex → L2D (ball base radius),
      (∀ first second, HasWeakDerivOn (ball base radius) first
        (restrictBall base outerRadius radius (solution second.succ)) (hessian first second)) ∧
      IsLocalWeakSolution operator (ball base radius)
        (WithLp.toLp 2 (Fin.cons (restrictBall base outerRadius radius (solution 0))
          (fun index => restrictBall base outerRadius radius (solution index.succ))) :
            H1amb (ball base radius)) (restrictBall base outerRadius radius source) ∧
      Nonempty (HasIteratedWeakDerivOn (ball base radius) 2
        (restrictBall base outerRadius radius (solution 0))) := by
  have hcompact : closedBall base radius ⊆ ball base outerRadius := closedBall_subset_ball hradii
  have hballs : ball base radius ⊆ ball base outerRadius := ball_subset_ball hradii.le
  obtain ⟨_constant, _hnonnegative, hestimate⟩ :=
    interior_H2_estimate_W12_of_isLipCoeff (n := 2) operator isOpen_ball hoperator
      (isCompact_closedBall base radius) hcompact
  have hsecond (first second : SpatialIndex) : ∃ value : L2D (closedBall base radius),
      HasWeakDerivOn (closedBall base radius) first
        (restrictL2 (Ω := closedBall base radius)
          (extendL2 isOpen_ball.measurableSet (solution second.succ))) value := by
    obtain ⟨value, hvalue, _⟩ := hestimate solution source hsolution first second
    exact ⟨value, hvalue⟩
  choose compactHessian hcompactHessian using hsecond
  let hessian (first second : SpatialIndex) : L2D (ball base radius) :=
    restrictL2 (Ω := ball base radius)
      (extendL2 isClosed_closedBall.measurableSet (compactHessian first second))
  have hhessian (first second : SpatialIndex) : HasWeakDerivOn (ball base radius) first
      (restrictBall base outerRadius radius (solution second.succ)) (hessian first second) := by
    have h := (hcompactHessian first second).restrict
      isClosed_closedBall.measurableSet isOpen_ball.measurableSet ball_subset_closedBall
    change HasWeakDerivOn (ball base radius) first
      (restrictL2 (Ω := ball base radius) (extendL2 isClosed_closedBall.measurableSet
        (restrictL2 (Ω := closedBall base radius)
          (extendL2 isOpen_ball.measurableSet (solution second.succ))))) (hessian first second) at h
    rw [BoundaryH3.restrictL2_extendL2_trans isOpen_ball.measurableSet
      isClosed_closedBall.measurableSet isOpen_ball.measurableSet ball_subset_closedBall hcompact] at h
    exact h
  have hgradient (index : SpatialIndex) : HasWeakDerivOn (ball base radius) index
      (restrictBall base outerRadius radius (solution 0))
      (restrictBall base outerRadius radius (solution index.succ)) :=
    (hasWeakDerivOn_of_mem_W12 hsolution.1 index).restrict
      isOpen_ball.measurableSet isOpen_ball.measurableSet hballs
  have hweak : HasWeakGradOn (ball base radius)
      (restrictBall base outerRadius radius (solution 0))
      (fun index => (restrictBall base outerRadius radius (solution index.succ) : SpatialPoint → ℝ)) := by
    intro test htest hsupport hsubset index
    exact hgradient index test htest hsupport hsubset
  have hlocal : LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
      source (solution 0) (fun index => solution index.succ) :=
    (isLocalWeakSolution_iff_localWeakSol operator hsolution.1
      (u := (solution 0 : SpatialPoint → ℝ)) (f := (source : SpatialPoint → ℝ))
      (G := fun index => (solution index.succ : SpatialPoint → ℝ))
      EventuallyEq.rfl (fun _ => EventuallyEq.rfl) EventuallyEq.rfl).mp hsolution
  have hrestricted := localWeakSol_restrictL2 isOpen_ball.measurableSet
    isOpen_ball.measurableSet hballs operator (solution 0) source
      (fun index => solution index.succ) hlocal
  have hpackage := isLocalWeakSolution_of_localWeakSol operator
    (Lp.memLp (restrictBall base outerRadius radius (solution 0)))
    (fun index => Lp.memLp (restrictBall base outerRadius radius (solution index.succ)))
    (Lp.memLp (restrictBall base outerRadius radius source)) hweak hrestricted
  have hclass (value : L2D (ball base radius)) : (Lp.memLp value).toLp value = value :=
    Lp.ext (Lp.memLp value).coeFn_toLp
  have hpackaged : IsLocalWeakSolution operator (ball base radius)
      (WithLp.toLp 2 (Fin.cons (restrictBall base outerRadius radius (solution 0))
        (fun index => restrictBall base outerRadius radius (solution index.succ))) :
          H1amb (ball base radius)) (restrictBall base outerRadius radius source) := by
    simpa only [hclass] using hpackage
  let firstFamilies (second : SpatialIndex) : HasIteratedWeakDerivOn (ball base radius) 1
      (restrictBall base outerRadius radius (solution second.succ)) :=
    HasIteratedWeakDerivOn.ofDeriv (fun first => hhessian first second)
      (fun first => HasIteratedWeakDerivOn.zero (hessian first second))
  exact ⟨hessian, hhessian, hpackaged,
    ⟨HasIteratedWeakDerivOn.ofDeriv hgradient firstFamilies⟩⟩

/-- Upper H2 is a genuine consequence of the reflected H1 weak equation. -/
theorem exists_upper_H2
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (normal : SpatialIndex) (base : SpatialPoint) {radius outerRadius : ℝ}
    (hradii : radius < outerRadius)
    (solution : H1amb (ball base outerRadius)) (source : L2D (ball base outerRadius))
    (hsolution : IsLocalWeakSolution operator (ball base outerRadius) solution source) :
    Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) 2
      (restrictUpper normal base radius (restrictBall base outerRadius radius (solution 0)))) := by
  obtain ⟨_hessian, _hhessian, _hsolutionInner, hregular⟩ :=
    exists_inner_ball_H2 operator hoperator base hradii solution source hsolution
  exact ⟨(Classical.choice hregular).restrict isOpen_ball.measurableSet
    (isOpen_openUpperHalfBall normal base radius).measurableSet inter_subset_left⟩

end JSPPenrose.BoundaryHigherRegularity
