module

public import JSPPenrose.UpperSourceTangentialDerivative
public import JSPPenrose.BoundaryNormalGainStep

/-!
Finite-order linear boundary regularity is proved by induction on the
upper-side source order. The base is the full-ball Lipschitz H2 estimate.
At the successor step the preceding gain supplies the upper derivatives
of the original solution. Its tangential derivative solves a derived
equation with one less source order, so the same induction hypothesis
applies. The original equation then recovers the normal derivatives.

All principal coefficient regularity is one-sided. The reflected full
coefficient is only required to be a Lipschitz elliptic operator.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

namespace JSPPenrose.BoundaryHigherRegularity

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

/-- Restriction from an outer full ball directly to an inner upper half-ball. -/
def upperClass (normal : SpatialIndex) (base : SpatialPoint) (outerRadius radius : ℝ)
    (value : L2D (ball base outerRadius)) : L2D (openUpperHalfBall normal base radius) :=
  restrictL2 (Ω := openUpperHalfBall normal base radius)
    (extendL2 isOpen_ball.measurableSet value)

/-- The canonical restricted ambient H1 tuple. -/
def ballSolution (base : SpatialPoint) (outerRadius radius : ℝ)
    (solution : H1amb (ball base outerRadius)) : H1amb (ball base radius) :=
  WithLp.toLp 2 (Fin.cons (restrictBall base outerRadius radius (solution 0))
    (fun index => restrictBall base outerRadius radius (solution index.succ)))

private theorem upperClass_after_ball
    (normal : SpatialIndex) (base : SpatialPoint) {outer middle radius : ℝ}
    (hmiddle : middle ≤ outer) (hradius : radius ≤ middle)
    (value : L2D (ball base outer)) :
    upperClass normal base middle radius (restrictBall base outer middle value) =
      upperClass normal base outer radius value := by
  exact BoundaryH3.restrictL2_extendL2_trans isOpen_ball.measurableSet isOpen_ball.measurableSet
    (isOpen_openUpperHalfBall normal base radius).measurableSet
    (inter_subset_left.trans (ball_subset_ball hradius)) (ball_subset_ball hmiddle) value

private theorem upperClass_after_upper
    (normal : SpatialIndex) (base : SpatialPoint) {outer middle radius : ℝ}
    (hmiddle : middle ≤ outer) (hradius : radius ≤ middle)
    (value : L2D (ball base outer)) :
    restrictL2 (Ω := openUpperHalfBall normal base radius)
        (extendL2 (isOpen_openUpperHalfBall normal base middle).measurableSet
          (upperClass normal base outer middle value)) =
      upperClass normal base outer radius value := by
  exact BoundaryH3.restrictL2_extendL2_trans isOpen_ball.measurableSet
    (isOpen_openUpperHalfBall normal base middle).measurableSet
    (isOpen_openUpperHalfBall normal base radius).measurableSet
    (inter_subset_inter_left _ (ball_subset_ball hradius))
    (inter_subset_left.trans (ball_subset_ball hmiddle)) value

private theorem restrictBall_trans
    (base : SpatialPoint) {outer middle radius : ℝ}
    (hmiddle : middle ≤ outer) (hradius : radius ≤ middle)
    (value : L2D (ball base outer)) :
    restrictBall base middle radius (restrictBall base outer middle value) =
      restrictBall base outer radius value :=
  BoundaryH3.restrictL2_extendL2_trans isOpen_ball.measurableSet isOpen_ball.measurableSet
    isOpen_ball.measurableSet (ball_subset_ball hradius) (ball_subset_ball hmiddle) value

private theorem even_restrictBall
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {outer radius : ℝ} (hradius : radius ≤ outer) (value : L2D (ball base outer))
    (heven : (fun point => value (reflection normal point)) =ᵐ[volume.restrict (ball base outer)] value) :
    (fun point => restrictBall base outer radius value (reflection normal point))
      =ᵐ[volume.restrict (ball base radius)] restrictBall base outer radius value := by
  have hrepresentative : (restrictBall base outer radius value : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] value :=
    coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
      (ball_subset_ball hradius) value
  have hpreimage : reflection normal ⁻¹' ball base radius = ball base radius := by
    ext point
    simp only [mem_preimage, mem_ball, reflection_dist_center normal base hbase]
  have hmeasure : MeasurePreserving (reflection normal) (volume.restrict (ball base radius))
      (volume.restrict (ball base radius)) := by
    have h := (reflection normal).measurePreserving.restrict_preimage
      (s := ball base radius) isOpen_ball.measurableSet
    rwa [hpreimage] at h
  have hreflect :
      (fun point => restrictBall base outer radius value (reflection normal point))
        =ᵐ[volume.restrict (ball base radius)] (fun point => value (reflection normal point)) :=
    hmeasure.quasiMeasurePreserving.ae hrepresentative
  have hevenSmall : (fun point => value (reflection normal point))
      =ᵐ[volume.restrict (ball base radius)] (value : SpatialPoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hradius) heven
  exact hreflect.trans (hevenSmall.trans hrepresentative.symm)

/-- Every finite upper-side source order gives two additional weak orders
for the even weak solution on each smaller upper half-ball. -/
theorem linear_boundary_gain_all_orders (order : ℕ)
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius outerRadius : ℝ) (hradius : 0 < radius) (hradii : radius < outerRadius)
    (matrix : TensorField)
    (hmatrix : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ matrix (closedUpperHalfSpace normal) point)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point ∈ ball base outerRadius, point normal = 0 → matrix point row column = 0)
    (hpositive : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      0 < matrix point normal normal)
    (hprincipal : ∀ point ∈ ball base outerRadius,
      operator.a point = reflectedMatrix normal matrix point)
    (solution : H1amb (ball base outerRadius)) (source : L2D (ball base outerRadius))
    (hsolution : IsLocalWeakSolution operator (ball base outerRadius) solution source)
    (heven : (fun point => solution 0 (reflection normal point))
      =ᵐ[volume.restrict (ball base outerRadius)] solution 0)
    (hsource : HasIteratedWeakDerivOn (openUpperHalfBall normal base outerRadius) order
      (restrictUpper normal base outerRadius source)) :
    Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) (order + 2)
      (upperClass normal base outerRadius radius (solution 0))) := by
  induction order generalizing radius outerRadius solution source with
  | zero =>
    obtain ⟨hregular⟩ := exists_upper_H2 operator hoperator normal base hradii solution source hsolution
    have hclass : restrictUpper normal base radius (restrictBall base outerRadius radius (solution 0)) =
        upperClass normal base outerRadius radius (solution 0) :=
      upperClass_after_ball normal base hradii.le le_rfl (solution 0)
    exact ⟨hregular.congr hclass⟩
  | succ order ih =>
    let middle := (radius + outerRadius) / 2
    have hmiddle : radius < middle := by dsimp only [middle]; linarith
    have hmiddleOuter : middle < outerRadius := by dsimp only [middle]; linarith
    have hmiddlePositive : 0 < middle := hradius.trans hmiddle
    have hupperSubset : openUpperHalfBall normal base middle ⊆ openUpperHalfBall normal base outerRadius :=
      inter_subset_inter_left _ (ball_subset_ball hmiddleOuter.le)
    have hclosedSubset : closedBall base middle ∩ closedUpperHalfSpace normal ⊆
        closedBall base outerRadius ∩ closedUpperHalfSpace normal :=
      inter_subset_inter_left _ (closedBall_subset_closedBall hmiddleOuter.le)
    have hmatrixMiddle := fun point hpoint => hmatrix point (hclosedSubset hpoint)
    have hpositiveMiddle := fun point hpoint => hpositive point (hclosedSubset hpoint)
    have hprincipalMiddle := fun point hpoint => hprincipal point (ball_subset_ball hmiddleOuter.le hpoint)
    obtain ⟨previous⟩ := ih middle outerRadius hmiddlePositive hmiddleOuter hmatrix hmixed
      hpositive hprincipal solution source hsolution heven (hsource.mono (Nat.le_succ order))
    obtain ⟨hessian, hhessian, hsolutionMiddle, _h2Middle⟩ :=
      exists_inner_ball_H2 operator hoperator base hmiddleOuter solution source hsolution
    let solutionMiddle := ballSolution base outerRadius middle solution
    let sourceMiddle := restrictBall base outerRadius middle source
    have hsolutionMiddle' : IsLocalWeakSolution operator (ball base middle) solutionMiddle sourceMiddle :=
      hsolutionMiddle
    have hprevious : HasIteratedWeakDerivOn (openUpperHalfBall normal base middle) (order + 2)
        (restrictUpper normal base middle (solutionMiddle 0)) := by
      have hclass : restrictUpper normal base middle (solutionMiddle 0) =
          upperClass normal base outerRadius middle (solution 0) :=
        upperClass_after_ball normal base hmiddleOuter.le le_rfl (solution 0)
      exact previous.congr hclass.symm
    have hsourceMiddle : HasIteratedWeakDerivOn (openUpperHalfBall normal base middle) (order + 1)
        (restrictUpper normal base middle sourceMiddle) := by
      have h := hsource.restrict (isOpen_openUpperHalfBall normal base outerRadius).measurableSet
        (isOpen_openUpperHalfBall normal base middle).measurableSet hupperSubset
      have hclass : restrictL2 (Ω := openUpperHalfBall normal base middle)
          (extendL2 (isOpen_openUpperHalfBall normal base outerRadius).measurableSet
            (restrictUpper normal base outerRadius source)) =
          restrictUpper normal base middle sourceMiddle := by
        change restrictL2 (Ω := openUpperHalfBall normal base middle)
            (extendL2 (isOpen_openUpperHalfBall normal base outerRadius).measurableSet
              (upperClass normal base outerRadius outerRadius source)) =
          upperClass normal base middle middle (restrictBall base outerRadius middle source)
        exact (upperClass_after_upper normal base le_rfl hmiddleOuter.le source).trans
          (upperClass_after_ball normal base hmiddleOuter.le le_rfl source).symm
      exact h.congr hclass
    have hevenMiddle := even_restrictBall normal base hbase hmiddleOuter.le (solution 0) heven
    have hsourceEven := source_even_of_reflected_isLocalWeakSolution normal base hbase outerRadius
      matrix operator hprincipal htransport hzeroth solution source hsolution heven
    have htangential (tangent : SpatialIndex) (htangent : tangent ≠ normal) :
        Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) (order + 2)
          (restrictUpper normal base radius
            (restrictBall base outerRadius radius (solution tangent.succ)))) := by
      obtain ⟨sourceDerivative, hsourceDerivative⟩ := exists_tangential_source_derivative
        normal tangent htangent base hbase hmiddlePositive hmiddleOuter source hsourceEven order hsource
      obtain ⟨firstSource, hfirstSolution, hfirstSourceRegular, hfirstEven, _hfirstSourceEven⟩ :=
        exists_tangential_equation_with_regular_upper_source operator hoperator htransport hzeroth
          normal tangent htangent base hbase middle outerRadius hmiddlePositive.le hmiddleOuter matrix
          hmatrixMiddle hmixed hprincipalMiddle order solutionMiddle sourceMiddle sourceDerivative hessian
          hsolutionMiddle' hhessian hsourceDerivative hevenMiddle hprevious hsourceMiddle
      let firstSolution : H1amb (ball base middle) :=
        WithLp.toLp 2 (Fin.cons (solutionMiddle tangent.succ)
          (fun direction => hessian direction tangent))
      obtain ⟨firstRegular⟩ := ih radius middle hradius hmiddle hmatrixMiddle
        (fun row column hne point hp hz => hmixed row column hne point
          (ball_subset_ball hmiddleOuter.le hp) hz)
        hpositiveMiddle hprincipalMiddle firstSolution firstSource hfirstSolution hfirstEven
        (Classical.choice hfirstSourceRegular)
      have hclass : upperClass normal base middle radius (firstSolution 0) =
          restrictUpper normal base radius (restrictBall base outerRadius radius (solution tangent.succ)) := by
        change upperClass normal base middle radius
            (restrictBall base outerRadius middle (solution tangent.succ)) = _
        change upperClass normal base middle radius
            (restrictBall base outerRadius middle (solution tangent.succ)) =
          upperClass normal base radius radius
            (restrictBall base outerRadius radius (solution tangent.succ))
        exact (upperClass_after_ball normal base hmiddleOuter.le hmiddle.le
          (solution tangent.succ)).trans
            (upperClass_after_ball normal base hradii.le le_rfl (solution tangent.succ)).symm
      exact ⟨firstRegular.congr hclass⟩
    obtain ⟨innerHessian, hinnerHessian, hinnerSolution, _h2Inner⟩ :=
      exists_inner_ball_H2 operator hoperator base hradii solution source hsolution
    let innerSolution := ballSolution base outerRadius radius solution
    let innerSource := restrictBall base outerRadius radius source
    have hsourceInner : HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) (order + 1)
        (restrictUpper normal base radius innerSource) := by
      have h := hsource.restrict (isOpen_openUpperHalfBall normal base outerRadius).measurableSet
        (isOpen_openUpperHalfBall normal base radius).measurableSet
        (inter_subset_inter_left _ (ball_subset_ball hradii.le))
      have hclass : restrictL2 (Ω := openUpperHalfBall normal base radius)
          (extendL2 (isOpen_openUpperHalfBall normal base outerRadius).measurableSet
            (restrictUpper normal base outerRadius source)) =
          restrictUpper normal base radius innerSource := by
        change restrictL2 (Ω := openUpperHalfBall normal base radius)
            (extendL2 (isOpen_openUpperHalfBall normal base outerRadius).measurableSet
              (upperClass normal base outerRadius outerRadius source)) =
          upperClass normal base radius radius (restrictBall base outerRadius radius source)
        exact (upperClass_after_upper normal base le_rfl hradii.le source).trans
          (upperClass_after_ball normal base hradii.le le_rfl source).symm
      exact h.congr hclass
    have hpreviousInner : HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) (order + 2)
        (restrictUpper normal base radius (innerSolution 0)) := by
      have h := previous.restrict (isOpen_openUpperHalfBall normal base middle).measurableSet
        (isOpen_openUpperHalfBall normal base radius).measurableSet
        (inter_subset_inter_left _ (ball_subset_ball hmiddle.le))
      have hclass : restrictL2 (Ω := openUpperHalfBall normal base radius)
          (extendL2 (isOpen_openUpperHalfBall normal base middle).measurableSet
            (upperClass normal base outerRadius middle (solution 0))) =
          restrictUpper normal base radius (innerSolution 0) := by
        change restrictL2 (Ω := openUpperHalfBall normal base radius)
            (extendL2 (isOpen_openUpperHalfBall normal base middle).measurableSet
              (upperClass normal base outerRadius middle (solution 0))) =
          upperClass normal base radius radius (restrictBall base outerRadius radius (solution 0))
        exact (upperClass_after_upper normal base hmiddleOuter.le hmiddle.le (solution 0)).trans
          (upperClass_after_ball normal base hradii.le le_rfl (solution 0)).symm
      exact h.congr hclass
    obtain ⟨result⟩ := upper_gain_from_tangential_gain operator hoperator htransport hzeroth
      normal base hbase radius hradius.le (order + 1) matrix
      (fun point hpoint => hmatrix point
        (inter_subset_inter_left _ (closedBall_subset_closedBall hradii.le) hpoint))
      (fun point hpoint => hpositive point
        (inter_subset_inter_left _ (closedBall_subset_closedBall hradii.le) hpoint))
      (fun point hpoint => hprincipal point (ball_subset_ball hradii.le hpoint))
      innerSolution innerSource innerHessian hinnerSolution hinnerHessian hsourceInner hpreviousInner
      (fun tangent htangent => Classical.choice (htangential tangent htangent))
    have hclass : restrictUpper normal base radius (innerSolution 0) =
        upperClass normal base outerRadius radius (solution 0) :=
      upperClass_after_ball normal base hradii.le le_rfl (solution 0)
    exact ⟨result.congr hclass⟩

end JSPPenrose.BoundaryHigherRegularity
