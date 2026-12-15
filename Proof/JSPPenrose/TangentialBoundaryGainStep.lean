module

public import JSPPenrose.ReflectedWeakSourceParity
public import JSPPenrose.HigherTangentialSource
public import JSPPenrose.ReflectedTangentialC3Data
public import EllipticPdes.Regularity.IteratedRestrict

/-!
The forcing of the tangentially differentiated equation has the weak
order required for the preceding boundary induction step. Its full-ball
weak equation is derived from the original one. The regularity statement
uses only upper-side jets of the coefficient and previously obtained
weak derivative families of the original solution and source.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal Matrix.Norms.Elementwise

namespace JSPPenrose.BoundaryHigherRegularity

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection JSPPenrose.HalfBallHigherEmbedding

/-- The restriction is extension by zero followed by the canonical L2 restriction. -/
def restrictUpper (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (value : L2D (ball base radius)) : L2D (openUpperHalfBall normal base radius) :=
  restrictL2 (Ω := openUpperHalfBall normal base radius)
    (extendL2 isOpen_ball.measurableSet value)

private theorem restrictUpper_coe
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (value : L2D (ball base radius)) :
    (restrictUpper normal base radius value : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] value :=
  coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet
    (isOpen_openUpperHalfBall normal base radius).measurableSet inter_subset_left value

private theorem partialD_first_extension_eq_upper
    (normal tangent direction : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (matrix : TensorField) (extension : SpatialPoint → ℝ)
    (row column : SpatialIndex)
    (hagrees : ∀ point ∈ closedBall base radius,
      extension point = signedExtension normal
        (reflectionSign normal row * reflectionSign normal column)
        (withinPartial normal tangent (fun other => matrix other row column)) point) :
    partialD direction extension =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
      withinPartial normal direction (withinPartial normal tangent
        (fun other => matrix other row column)) := by
  filter_upwards [ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
    with point hpoint
  have hequal : extension =ᶠ[𝓝 point]
      withinPartial normal tangent (fun other => matrix other row column) := by
    filter_upwards [(isOpen_openUpperHalfBall normal base radius).mem_nhds hpoint]
      with other hother
    rw [hagrees other (ball_subset_closedBall hother.1),
      signedExtension_of_nonneg normal _ _ (show 0 < other normal from hother.2).le]
  have hderivative := congrArg (fun value : SpatialPoint →L[ℝ] ℝ =>
    value (EuclideanSpace.single direction 1)) hequal.fderiv_eq
  change partialD direction extension point = _
  rw [show partialD direction extension point =
    partialD direction (withinPartial normal tangent (fun other => matrix other row column)) point
      from hderivative]
  exact (withinPartial_eq_partialDerivative normal direction
    (withinPartial normal tangent (fun other => matrix other row column))
    (show 0 < point normal from hpoint.2)).symm

/-- This is the regularity-producing forcing step in the boundary induction.
The first and second weak derivatives on the full ball are supplied by the
linear H2 estimate. The two upper-side families are the preceding induction
conclusion and the assumed source order. No differentiated equation is assumed. -/
theorem exists_tangential_equation_with_regular_upper_source
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (normal tangent : SpatialIndex) (htangent : tangent ≠ normal)
    (base : SpatialPoint) (hbase : base normal = 0)
    (radius outerRadius : ℝ) (hradius : 0 ≤ radius) (houter : radius < outerRadius)
    (matrix : TensorField)
    (hmatrix : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ matrix (closedUpperHalfSpace normal) point)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point ∈ ball base outerRadius, point normal = 0 → matrix point row column = 0)
    (hprincipal : ∀ point ∈ ball base radius,
      operator.a point = reflectedMatrix normal matrix point)
    (order : ℕ)
    (solution : H1amb (ball base radius)) (source sourceDerivative : L2D (ball base radius))
    (hessian : SpatialIndex → SpatialIndex → L2D (ball base radius))
    (hsolution : IsLocalWeakSolution operator (ball base radius) solution source)
    (hhessian : ∀ first second, HasWeakDerivOn (ball base radius) first
      (solution second.succ) (hessian first second))
    (hsourceDerivative : HasWeakDerivOn (ball base radius) tangent source sourceDerivative)
    (heven : (fun point => solution 0 (reflection normal point))
      =ᵐ[volume.restrict (ball base radius)] solution 0)
    (hupperSolution : HasIteratedWeakDerivOn (openUpperHalfBall normal base radius)
      (order + 2) (restrictUpper normal base radius (solution 0)))
    (hupperSource : HasIteratedWeakDerivOn (openUpperHalfBall normal base radius)
      (order + 1) (restrictUpper normal base radius source)) :
    ∃ differentiatedSource : L2D (ball base radius),
      IsLocalWeakSolution operator (ball base radius)
        (WithLp.toLp 2 (Fin.cons (solution tangent.succ)
          (fun direction => hessian direction tangent)) : H1amb (ball base radius))
        differentiatedSource ∧
      Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) order
        (restrictUpper normal base radius differentiatedSource)) ∧
      ((fun point => solution tangent.succ (reflection normal point))
        =ᵐ[volume.restrict (ball base radius)] solution tangent.succ) ∧
      ((fun point => differentiatedSource (reflection normal point))
        =ᵐ[volume.restrict (ball base radius)] differentiatedSource) := by
  let region := ball base radius
  let upper := openUpperHalfBall normal base radius
  let restrict := restrictUpper normal base radius
  let gradient (index : SpatialIndex) : L2D region := solution index.succ
  have hgradient (index : SpatialIndex) : HasWeakDerivOn region index (solution 0) (gradient index) :=
    hasWeakDerivOn_of_mem_W12 hsolution.1 index
  have hlocal : LocalWeakSol region operator.a operator.b operator.c source
      (solution 0) (fun index => gradient index) :=
    (isLocalWeakSolution_iff_localWeakSol operator hsolution.1
      (u := (solution 0 : SpatialPoint → ℝ)) (f := (source : SpatialPoint → ℝ))
      (G := fun index => (gradient index : SpatialPoint → ℝ))
      EventuallyEq.rfl (fun _ => EventuallyEq.rfl) EventuallyEq.rfl).mp hsolution
  have hmatrixEntry (row column : SpatialIndex) (point : SpatialPoint)
      (hpoint : point ∈ closedBall base radius ∩ closedUpperHalfSpace normal) :
      ContDiffWithinAt ℝ 2 (fun other => matrix other row column)
        (closedUpperHalfSpace normal) point :=
    ((tensorEntryMap row column).contDiff.contDiffAt.comp_contDiffWithinAt point
      (hmatrix point hpoint)).of_le (by simp)
  obtain ⟨first, constant, bound, hfirstLip, hfirstBound, hfirstAgree⟩ :=
    exists_bounded_lipschitz_reflected_tangent normal tangent htangent base hbase radius outerRadius
      hradius houter matrix hmatrixEntry hmixed
  have hfirst (row column : SpatialIndex) :
      coeffDa operator.toEllipticCoeff tangent row column
        =ᵐ[volume.restrict region] first row column :=
    coeffDa_reflected_tangent_ae_eq normal tangent htangent base hbase radius matrix hmatrixEntry
      operator.toEllipticCoeff hprincipal first hfirstAgree row column
  have hpair (row column : SpatialIndex) :
      WeakBddPair column (first row column) (partialD column (first row column)) :=
    BoundaryH3.weakBddPair_of_lipschitz column (hfirstLip row column)
      ⟨bound, Eventually.of_forall (fun point => hfirstBound point row column)⟩
  obtain ⟨differentiatedSource, hsourceRepresentation, _hsourceNorm, hfirstSolution⟩ :=
    BoundaryH3.exists_differentiated_isLocalWeakSolution isOpen_ball operator hoperator
      htransport hzeroth tangent first (fun row column => partialD column (first row column))
      hfirst hpair bound (constant : ℝ)
      (fun row column => Eventually.of_forall (fun point => hfirstBound point row column))
      (fun row column => Eventually.of_forall
        (BoundaryH3.partialD_abs_le_of_lipschitz column (hfirstLip row column)))
      (solution 0) gradient hessian source sourceDerivative hgradient hhessian hsourceDerivative hlocal
  have hupperOpen : IsOpen upper := isOpen_openUpperHalfBall normal base radius
  have hsubset : upper ⊆ region := inter_subset_left
  have hfirstUpper (index : SpatialIndex) :
      hupperSolution.D [index] = restrict (gradient index) := by
    apply NormalFourthDerivative.weakDerivOn_unique_of_isOpen hupperOpen index
    · exact (hupperSolution.mono (show 1 ≤ order + 2 by omega)).hasWeakDerivOn_D_singleton index
    · exact (hgradient index).restrict isOpen_ball.measurableSet hupperOpen.measurableSet hsubset
  have hsecondUpper (firstIndex secondIndex : SpatialIndex) :
      hupperSolution.D [firstIndex, secondIndex] = restrict (hessian firstIndex secondIndex) := by
    apply NormalFourthDerivative.weakDerivOn_unique_of_isOpen hupperOpen firstIndex
    · have h := hupperSolution.D_step firstIndex [secondIndex] (by simp)
      simpa only [hfirstUpper secondIndex] using h
    · exact (hhessian firstIndex secondIndex).restrict
        isOpen_ball.measurableSet hupperOpen.measurableSet hsubset
  have hsourceUpper : hupperSource.D [tangent] = restrict sourceDerivative := by
    apply NormalFourthDerivative.weakDerivOn_unique_of_isOpen hupperOpen tangent
    · exact hupperSource.hasWeakDerivOn_D_singleton tangent
    · exact hsourceDerivative.restrict isOpen_ball.measurableSet hupperOpen.measurableSet hsubset
  have hsourceRegular : HasIteratedWeakDerivOn upper order (restrict sourceDerivative) :=
    (hupperSource.deriv tangent).congr hsourceUpper
  have hgradientRegular (index : SpatialIndex) :
      HasIteratedWeakDerivOn upper order (restrict (gradient index)) :=
    (hupperSolution.deriv₁ index).congr (hfirstUpper index)
  have hhessianRegular (firstIndex secondIndex : SpatialIndex) :
      HasIteratedWeakDerivOn upper order (restrict (hessian firstIndex secondIndex)) :=
    (hupperSolution.deriv₂ secondIndex firstIndex).congr (hsecondUpper firstIndex secondIndex)
  obtain ⟨upperSource, hupperRepresentation, hupperRegular⟩ :=
    HigherTangentialSource.exists_first_tangential_source_regular normal tangent base hbase
      radius hradius order matrix hmatrix (restrict sourceDerivative)
      (fun index => restrict (gradient index)) (fun firstIndex secondIndex => restrict (hessian firstIndex secondIndex))
      hsourceRegular hgradientRegular hhessianRegular
  have hfirstUpperRepresentation (row column : SpatialIndex) :
      first row column =ᵐ[volume.restrict upper]
        withinPartial normal tangent (fun other => matrix other row column) := by
    filter_upwards [ae_restrict_mem hupperOpen.measurableSet] with point hpoint
    rw [hfirstAgree row column point (ball_subset_closedBall hpoint.1),
      signedExtension_of_nonneg normal _ _ (show 0 < point normal from hpoint.2).le]
  have hsecondUpperRepresentation (row column : SpatialIndex) :
      partialD column (first row column) =ᵐ[volume.restrict upper]
        withinPartial normal column (withinPartial normal tangent (fun other => matrix other row column)) :=
    partialD_first_extension_eq_upper normal tangent column base radius matrix (first row column)
      row column (hfirstAgree row column)
  have hsourceClass : restrict differentiatedSource = upperSource := by
    apply Lp.ext
    filter_upwards [restrictUpper_coe normal base radius differentiatedSource,
      ae_restrict_of_ae_restrict_of_subset hsubset hsourceRepresentation,
      hupperRepresentation, restrictUpper_coe normal base radius sourceDerivative,
      Filter.eventually_all.mpr (fun index => restrictUpper_coe normal base radius (gradient index)),
      Filter.eventually_all.mpr (fun row => Filter.eventually_all.mpr
        (fun column => restrictUpper_coe normal base radius (hessian row column))),
      Filter.eventually_all.mpr (fun row => Filter.eventually_all.mpr (hfirstUpperRepresentation row)),
      Filter.eventually_all.mpr (fun row => Filter.eventually_all.mpr (hsecondUpperRepresentation row))]
      with point hrestrict hsourceFull hsourceUpper hsourceDerivativePoint hgradientPoint hhessianPoint
        hfirstPoint hsecondPoint
    rw [hrestrict, hsourceFull, hsourceUpper, hsourceDerivativePoint]
    congr 1
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro column _
    rw [hfirstPoint row column, hsecondPoint row column,
      hgradientPoint row, hhessianPoint column row]
  have hgradientParity := weak_gradient_parity_of_even_value normal base hbase radius
    (solution 0) (fun index => gradient index) (Lp.memLp (solution 0))
    (fun index => Lp.memLp (gradient index))
    (EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hsolution.1) heven tangent
  have hfirstEven : (fun point => gradient tangent (reflection normal point))
      =ᵐ[volume.restrict region] gradient tangent := by
    filter_upwards [hgradientParity] with point hpoint
    simpa only [reflectionSign, ite_eq_right htangent, one_mul] using hpoint.symm
  have hsourceEven := source_even_of_reflected_isLocalWeakSolution normal base hbase radius
    matrix operator hprincipal htransport hzeroth
    (WithLp.toLp 2 (Fin.cons (gradient tangent) (fun direction => hessian direction tangent)))
    differentiatedSource hfirstSolution hfirstEven
  refine ⟨differentiatedSource, hfirstSolution, ?_, hfirstEven, hsourceEven⟩
  exact ⟨(Classical.choice hupperRegular).congr hsourceClass.symm⟩

end JSPPenrose.BoundaryHigherRegularity
