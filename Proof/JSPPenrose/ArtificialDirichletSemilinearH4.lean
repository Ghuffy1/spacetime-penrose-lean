module

public import JSPPenrose.ArtificialDirichletSourceH2

/-!
The full reflected equation with an upper H2 source yields upper H4.
The actual semilinear application first derives the required source H2
from the same H1 solution on a larger ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection JSPPenrose.WeakRegularizedSource
open JSPPenrose.BoundaryH3 JSPPenrose.BoundaryH4

theorem exists_upper_H4_of_odd_solution
    {radius middleRadius h2Radius outerRadius : ℝ} (hradius : 0 < radius)
    (hmiddle : radius < middleRadius) (hh2 : middleRadius < h2Radius) (houter : h2Radius < outerRadius)
    (matrix : TensorField) (operator : FullEllipticOp 3)
    (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (hprincipal : ∀ point ∈ ball (0 : SpatialPoint) outerRadius,
      operator.a point = reflectedMatrix 0 matrix point)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (hregular : ∀ row column, ∀ point ∈ closedBall (0 : SpatialPoint) h2Radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 3 (fun other => matrix other row column) (closedUpperHalfSpace 0) point)
    (hmixed : ∀ row column, ¬(row = (0 : SpatialIndex) ↔ column = 0) →
      ∀ point ∈ ball (0 : SpatialPoint) outerRadius, point 0 = 0 → matrix point row column = 0)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hpositive : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      ellipticity ≤ matrix point 0 0)
    (extension : H1amb (ball (0 : SpatialPoint) outerRadius))
    (extendedSource : L2D (ball (0 : SpatialPoint) outerRadius))
    (hsolution : IsLocalWeakSolution operator (ball (0 : SpatialPoint) outerRadius) extension extendedSource)
    (source : L2D (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius))
    (sourceRegularity : HasIteratedWeakDerivOn (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius) 2 source)
    (hsource : (extendedSource : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) outerRadius)]
        signedExtension 0 (-1)
          (extendL2 (isOpen_openUpperHalfBall 0 (0 : SpatialPoint) outerRadius).measurableSet source)) :
    ∃ upperValue : L2D (openUpperHalfBall 0 (0 : SpatialPoint) radius),
      Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall 0 (0 : SpatialPoint) radius) 4 upperValue) ∧
      ((upperValue : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)]
        (extension 0 : SpatialPoint → ℝ)) := by
  classical
  let upper := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) radius
  let outerUpper := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) outerRadius
  have hupperOpen : IsOpen upper := isOpen_openUpperHalfBall 0 0 radius
  have houterUpperMeasurable : MeasurableSet outerUpper :=
    (isOpen_openUpperHalfBall 0 0 outerRadius).measurableSet
  have hradiusOuter : radius < outerRadius := (hmiddle.trans hh2).trans houter
  have hmiddleOuter : middleRadius < outerRadius := hh2.trans houter
  have hupperOuter : upper ⊆ ball (0 : SpatialPoint) outerRadius :=
    inter_subset_left.trans (ball_subset_ball hradiusOuter.le)
  have hupperSubset : upper ⊆ outerUpper := inter_subset_inter_left _ (ball_subset_ball hradiusOuter.le)
  obtain ⟨thirdCoefficients⟩ := exists_boundaryThirdDerivativeCoefficients operator hoperator matrix
    (0 : SpatialPoint) (by simp) radius middleRadius outerRadius hradius.le hmiddle hmiddleOuter
    (fun row column point hpoint =>
      (hregular row column point ⟨closedBall_subset_closedBall hh2.le hpoint.1, hpoint.2⟩).of_le
        (by norm_num : (2 : ℕ∞ω) ≤ 3))
    hmixed hprincipal
  let sourceFirst := fun direction : SpatialIndex => sourceRegularity.D [direction]
  let sourceSecond := fun first second : SpatialIndex => sourceRegularity.D [second, first]
  have hsourceFirst (direction : SpatialIndex) : HasWeakDerivOn outerUpper direction source (sourceFirst direction) :=
    sourceRegularity.hasWeakDerivOn_D_singleton direction
  have hsourceSecond (first second : SpatialIndex) :
      HasWeakDerivOn outerUpper second (sourceFirst first) (sourceSecond first second) :=
    sourceRegularity.D_step second [first] (by simp)
  obtain ⟨upperValue, ⟨h3⟩, h3Rep⟩ := exists_upper_H3_of_odd_solution
    hradius hmiddle hmiddleOuter operator hoperator htransport hzeroth thirdCoefficients
      extension extendedSource hsolution source sourceFirst hsourceFirst hsource
  let upperGradient := fun direction : SpatialIndex => h3.D [direction]
  let upperHessian := fun first second : SpatialIndex => h3.D [first, second]
  let upperThird := fun direction first second : SpatialIndex => h3.D [direction, first, second]
  have hfirst (direction : SpatialIndex) : HasWeakDerivOn upper direction upperValue (upperGradient direction) :=
    h3.hasWeakDerivOn_D_singleton direction
  have hsecond (first second : SpatialIndex) :
      HasWeakDerivOn upper first (upperGradient second) (upperHessian first second) :=
    h3.D_step first [second] (by simp)
  have hthird (direction first second : SpatialIndex) :
      HasWeakDerivOn upper direction (upperHessian first second) (upperThird direction first second) :=
    h3.D_step direction [first, second] (by simp)
  have hgradient (direction : SpatialIndex) : HasWeakDerivOn (ball (0 : SpatialPoint) outerRadius)
      direction (extension 0) (extension direction.succ) :=
    hasWeakDerivOn_of_mem_W12 hsolution.1 direction
  have hgradientRep (direction : SpatialIndex) : (extension direction.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] upperGradient direction :=
    derivative_class_eq_on_open_of_representations isOpen_ball.measurableSet hupperOpen hupperOuter
      direction h3Rep.symm (hgradient direction) (hfirst direction)
  have hplain : LocalWeakSol (ball (0 : SpatialPoint) outerRadius) operator.a operator.b operator.c
      extendedSource (extension 0) (fun direction => extension direction.succ) :=
    (isLocalWeakSolution_iff_localWeakSol operator hsolution.1 Filter.EventuallyEq.rfl
      (fun _ => Filter.EventuallyEq.rfl) Filter.EventuallyEq.rfl).mp hsolution
  have hsecondEquation := exists_second_equations_of_odd_source_and_upper_H3
    operator hoperator htransport hzeroth hradius hmiddle hh2 houter matrix hregular hmixed
      (fun point hp => hprincipal point (ball_subset_ball houter.le hp))
      source sourceFirst sourceSecond hsourceFirst hsourceSecond
      (extension 0) extendedSource (fun direction => extension direction.succ) hsource hgradient hplain
      upperGradient upperHessian upperThird hgradientRep hsecond hthird
  let restrictUpper := fun value : L2D (ball (0 : SpatialPoint) outerRadius) =>
    restrictL2 (Ω := upper) (extendL2 isOpen_ball.measurableSet value)
  let localSource := restrictL2 (Ω := upper) (extendL2 houterUpperMeasurable source)
  let localSourceFirst := fun direction : SpatialIndex =>
    restrictL2 (Ω := upper) (extendL2 houterUpperMeasurable (sourceFirst direction))
  let localSourceSecond := fun direction : SpatialIndex =>
    restrictL2 (Ω := upper) (extendL2 houterUpperMeasurable (sourceSecond direction 0))
  have hlocalSourceFirst (direction : SpatialIndex) :
      HasWeakDerivOn upper direction localSource (localSourceFirst direction) :=
    hasWeakDerivOn_restrictL2 houterUpperMeasurable hupperOpen.measurableSet hupperSubset
      direction (hsourceFirst direction)
  have hlocalSourceSecond (direction : SpatialIndex) :
      HasWeakDerivOn upper 0 (localSourceFirst direction) (localSourceSecond direction) :=
    hasWeakDerivOn_restrictL2 houterUpperMeasurable hupperOpen.measurableSet hupperSubset
      0 (hsourceSecond direction 0)
  have hsourceOriginal : (extendedSource : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) outerRadius)]
        signedExtension 0 (-1)
          (extendL2 houterUpperMeasurable source : SpatialPoint → ℝ) := hsource
  have hsourceUpper : (extendedSource : SpatialPoint → ℝ) =ᵐ[volume.restrict upper] localSource := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hupperOuter hsourceOriginal,
      ae_restrict_of_ae (coeFn_extendL2 houterUpperMeasurable source),
      coeFn_restrictL2_extendL2_of_subset houterUpperMeasurable hupperOpen.measurableSet hupperSubset source,
      ae_restrict_mem hupperOpen.measurableSet] with point hs he hr hp
    calc
      (extendedSource : SpatialPoint → ℝ) point =
          signedExtension 0 (-1) (extendL2 houterUpperMeasurable source) point := hs
      _ = (extendL2 houterUpperMeasurable source : SpatialPoint → ℝ) point :=
        signedExtension_of_nonneg 0 (-1) _ (show 0 < point 0 from hp.2).le
      _ = outerUpper.indicator (source : SpatialPoint → ℝ) point := he
      _ = (source : SpatialPoint → ℝ) point := indicator_of_mem (hupperSubset hp) _
      _ = (localSource : SpatialPoint → ℝ) point := hr.symm
  have hrestrictedValue : (restrictUpper (extension 0) : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] upperValue :=
    Filter.EventuallyEq.trans
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet hupperOpen.measurableSet
        hupperOuter (extension 0)) h3Rep.symm
  have hrestrictedSource : (restrictUpper extendedSource : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] localSource :=
    Filter.EventuallyEq.trans
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet hupperOpen.measurableSet
        hupperOuter extendedSource) hsourceUpper
  have hrestrictedGradient (direction : SpatialIndex) : (restrictUpper (extension direction.succ) : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] upperGradient direction :=
    Filter.EventuallyEq.trans
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet hupperOpen.measurableSet
        hupperOuter (extension direction.succ)) (hgradientRep direction)
  have hupperPlain : LocalWeakSol upper operator.a operator.b operator.c
      localSource upperValue (fun direction => upperGradient direction) :=
    JSPPenrose.localWeakSol_congr_representatives operator hrestrictedValue hrestrictedSource hrestrictedGradient
      (localWeakSol_restrictL2 isOpen_ball.measurableSet hupperOpen.measurableSet hupperOuter
        operator (extension 0) extendedSource (fun direction => extension direction.succ) hplain)
  have hupperZero : LocalWeakSol upper operator.a (fun _ _ => 0) (fun _ => 0)
      localSource upperValue (fun direction => upperGradient direction) := by
    simpa only [htransport, hzeroth] using hupperPlain
  have h4 : Nonempty (HasIteratedWeakDerivOn upper 4 upperValue) :=
    exists_iterated_H4_of_reflected_second_equations operator hoperator 0 0 (by simp)
      radius middleRadius hradius.le hmiddle matrix
      (fun row column point hpoint => hregular row column point
        ⟨closedBall_subset_closedBall (hmiddle.trans hh2).le hpoint.1, hpoint.2⟩)
      ellipticity hellipticity hpositive
      (fun point hp => hprincipal point (ball_subset_ball hmiddleOuter.le hp))
      upperValue localSource localSourceFirst localSourceSecond upperGradient upperHessian upperThird
      hfirst hlocalSourceFirst hlocalSourceSecond hsecond hthird hupperZero
      (fun first second hfirstTangent hsecondTangent => by
        obtain ⟨secondPartial, secondGradient, secondSource, hweak, hagree⟩ :=
          hsecondEquation second first hsecondTangent hfirstTangent
        exact ⟨secondPartial, secondGradient, secondSource, hweak, hagree⟩)
  exact ⟨upperValue, h4, h3Rep⟩


theorem exists_upper_H4_of_odd_semilinear_solution
    {radius middleRadius h2Radius sourceRadius h3Radius h3MiddleRadius sourceH1Radius outerRadius : ℝ}
    (hradius : 0 < radius) (hmiddle : radius < middleRadius) (hh2 : middleRadius < h2Radius)
    (hsource : h2Radius < sourceRadius) (hh3 : sourceRadius < h3Radius)
    (hh3Middle : h3Radius < h3MiddleRadius) (hsourceH1 : h3MiddleRadius < sourceH1Radius)
    (houter : sourceH1Radius < outerRadius)
    (matrix coefficient : TensorField) (operator : FullEllipticOp 3)
    (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (hprincipal : ∀ point ∈ ball (0 : SpatialPoint) outerRadius,
      operator.a point = reflectedMatrix 0 matrix point)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (hregular : ∀ row column, ∀ point ∈ closedBall (0 : SpatialPoint) h2Radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 3 (fun other => matrix other row column) (closedUpperHalfSpace 0) point)
    (hmixed : ∀ row column, ¬(row = (0 : SpatialIndex) ↔ column = 0) →
      ∀ point ∈ ball (0 : SpatialPoint) outerRadius, point 0 = 0 → matrix point row column = 0)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hpositiveMatrix : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      ellipticity ≤ matrix point 0 0)
    (thirdCoefficients : BoundaryThirdDerivativeCoefficients operator
      (0 : SpatialPoint) h3Radius h3MiddleRadius)
    (weight regularizer forcing : SpatialPoint → ℝ) (shift : SpatialPoint → SpatialPoint)
    (hcoefficient : ∀ point ∈ closedBall (0 : SpatialPoint) sourceH1Radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 coefficient (closedUpperHalfSpace 0) point)
    (hweight : ∀ point ∈ closedBall (0 : SpatialPoint) sourceH1Radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 weight (closedUpperHalfSpace 0) point)
    (hregularizer : ∀ point ∈ closedBall (0 : SpatialPoint) sourceH1Radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 regularizer (closedUpperHalfSpace 0) point)
    (hforcing : ∀ point ∈ closedBall (0 : SpatialPoint) sourceH1Radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 forcing (closedUpperHalfSpace 0) point)
    (hshift : ∀ point ∈ closedBall (0 : SpatialPoint) sourceH1Radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 shift (closedUpperHalfSpace 0) point)
    (hsymmetric : ∀ point ∈ closedBall (0 : SpatialPoint) sourceH1Radius ∩ closedUpperHalfSpace 0,
      (Elliptic.matrixCLM (coefficient point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ closedBall (0 : SpatialPoint) sourceH1Radius ∩ closedUpperHalfSpace 0,
      ∀ vector : SpatialPoint, vector ≠ 0 → 0 < ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hnonzero : ∀ point ∈ closedBall (0 : SpatialPoint) sourceH1Radius ∩ closedUpperHalfSpace 0,
      regularizer point ≠ 0)
    (solution : H1amb (ball (0 : SpatialPoint) outerRadius))
    (source : L2D (ball (0 : SpatialPoint) outerRadius))
    (hsolution : IsLocalWeakSolution operator (ball (0 : SpatialPoint) outerRadius) solution source)
    (hsourceFormula : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) outerRadius)]
      signedExtension 0 (-1) (fun point => weight point *
        RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
          (WithLp.toLp 2 (fun direction => solution direction.succ point) + shift point)
          (regularizer point) + forcing point)) :
    ∃ upperValue : L2D (openUpperHalfBall 0 (0 : SpatialPoint) radius),
      Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall 0 (0 : SpatialPoint) radius) 4 upperValue) ∧
      ((upperValue : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)]
        (solution 0 : SpatialPoint → ℝ)) := by
  have hsourcePositive : 0 < sourceRadius := ((hradius.trans hmiddle).trans hh2).trans hsource
  have hsourceOuter : sourceRadius < outerRadius := ((hh3.trans hh3Middle).trans hsourceH1).trans houter
  obtain ⟨upperSource, ⟨sourceRegularity⟩, hsourceRepresentation⟩ :=
    exists_upper_source_H2_of_odd_semilinear_solution hsourcePositive hh3 hh3Middle hsourceH1 houter
      operator hoperator htransport hzeroth thirdCoefficients solution source hsolution
      coefficient weight regularizer forcing shift hcoefficient hweight hregularizer hforcing hshift
      hsymmetric hpositive hnonzero hsourceFormula
  let restrict := BoundaryHigherRegularity.restrictBall (0 : SpatialPoint) outerRadius sourceRadius
  let restricted : H1amb (ball (0 : SpatialPoint) sourceRadius) := WithLp.toLp 2
    (Fin.cons (restrict (solution 0)) (fun direction => restrict (solution direction.succ)))
  obtain ⟨_hessian, _hhessian, hrestricted, _h2⟩ :=
    BoundaryHigherRegularity.exists_inner_ball_H2 operator hoperator (0 : SpatialPoint) hsourceOuter
      solution source hsolution
  obtain ⟨upperValue, h4, hvalue⟩ := exists_upper_H4_of_odd_solution hradius hmiddle hh2 hsource
    matrix operator hoperator
      (fun point hp => hprincipal point (ball_subset_ball hsourceOuter.le hp))
      htransport hzeroth hregular
      (fun row column hmixedIndex point hp hzero =>
        hmixed row column hmixedIndex point (ball_subset_ball hsourceOuter.le hp) hzero)
      ellipticity hellipticity hpositiveMatrix restricted (restrict source) hrestricted
      upperSource sourceRegularity hsourceRepresentation
  refine ⟨upperValue, h4, Filter.EventuallyEq.trans hvalue ?_⟩
  change (restrict (solution 0) : SpatialPoint → ℝ)
    =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)] (solution 0 : SpatialPoint → ℝ)
  exact ae_restrict_of_ae_restrict_of_subset
    (inter_subset_left.trans (ball_subset_ball ((hmiddle.trans hh2).trans hsource).le))
    (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
      (ball_subset_ball hsourceOuter.le) (solution 0))

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
