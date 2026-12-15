module

public import JSPPenrose.ArtificialDirichletH2
public import JSPPenrose.ArtificialDirichletTangentialSource
public import JSPPenrose.BoundaryThirdDerivatives
public import JSPPenrose.BoundaryLinearH2Base

/-!
Third derivatives for an odd reflected Dirichlet solution use tangential
derivatives of the full-ball source and its normal derivative only on the
upper side. The source may have arbitrary nonzero values at the flat face.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff ENNReal NNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection JSPPenrose.BoundaryH3 JSPPenrose.WeakNormalRecovery

theorem signedExtension_congr_on_upper_halfBall
    (normal : SpatialIndex) (sign radius : ℝ) {first second : SpatialPoint → ℝ}
    (hequal : first =ᵐ[volume.restrict (openUpperHalfBall normal (0 : SpatialPoint) radius)] second) :
    signedExtension normal sign first =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
      signedExtension normal sign second := by
  let upper := openUpperHalfBall normal (0 : SpatialPoint) radius
  let lower := ball (0 : SpatialPoint) radius ∩ lowerHalfSpace normal
  have hpreimage : reflection normal ⁻¹' upper = lower := by
    ext point
    simp only [upper, lower, openUpperHalfBall, mem_preimage, mem_inter_iff, mem_ball,
      dist_zero_right, (reflection normal).norm_map, upperHalfSpace, lowerHalfSpace,
      mem_setOf_eq, reflection_apply_normal, neg_pos]
  have hmeasure : MeasurePreserving (reflection normal) (volume.restrict lower) (volume.restrict upper) := by
    have h := (reflection normal).measurePreserving.restrict_preimage
      (s := upper) (isOpen_openUpperHalfBall normal (0 : SpatialPoint) radius).measurableSet
    rwa [hpreimage] at h
  have hupper : ∀ᵐ point ∂(volume.restrict (ball (0 : SpatialPoint) radius)),
      point ∈ upper → first point = second point :=
    ae_restrict_of_ae ((ae_restrict_iff'
      (isOpen_openUpperHalfBall normal (0 : SpatialPoint) radius).measurableSet).mp hequal)
  have hlower : ∀ᵐ point ∂(volume.restrict (ball (0 : SpatialPoint) radius)),
      point ∈ lower → first (reflection normal point) = second (reflection normal point) :=
    ae_restrict_of_ae ((ae_restrict_iff' (isOpen_ball.measurableSet.inter
      (measurableSet_lowerHalfSpace normal))).mp (hmeasure.quasiMeasurePreserving.ae hequal))
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point normal ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using volume_interface normal
  filter_upwards [hupper, hlower, ae_restrict_of_ae hnonzero,
    ae_restrict_mem isOpen_ball.measurableSet] with point hu hl hn hb
  rcases lt_or_gt_of_ne hn with hnegative | hpositive
  · rw [signedExtension_of_neg normal sign first hnegative,
      signedExtension_of_neg normal sign second hnegative, hl ⟨hb, hnegative⟩]
  · rw [signedExtension_of_nonneg normal sign first hpositive.le,
      signedExtension_of_nonneg normal sign second hpositive.le, hu ⟨hb, hpositive⟩]

theorem restricted_odd_source_representation
    (normal : SpatialIndex) {radius innerRadius : ℝ} (hradii : innerRadius ≤ radius)
    (source : L2D (openUpperHalfBall normal (0 : SpatialPoint) radius))
    (extendedSource : L2D (ball (0 : SpatialPoint) radius))
    (hsource : (extendedSource : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
      signedExtension normal (-1)
        (extendL2 (isOpen_openUpperHalfBall normal (0 : SpatialPoint) radius).measurableSet source)) :
    let innerUpper := openUpperHalfBall normal (0 : SpatialPoint) innerRadius
    let upperSource := restrictL2 (Ω := innerUpper)
      (extendL2 (isOpen_openUpperHalfBall normal (0 : SpatialPoint) radius).measurableSet source)
    (restrictL2 (Ω := ball (0 : SpatialPoint) innerRadius)
      (extendL2 isOpen_ball.measurableSet extendedSource) : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) innerRadius)]
        signedExtension normal (-1)
          (extendL2 (isOpen_openUpperHalfBall normal (0 : SpatialPoint) innerRadius).measurableSet upperSource) := by
  let innerUpper := openUpperHalfBall normal (0 : SpatialPoint) innerRadius
  let hinner : MeasurableSet innerUpper := (isOpen_openUpperHalfBall normal 0 innerRadius).measurableSet
  let extended := extendL2 (isOpen_openUpperHalfBall normal 0 radius).measurableSet source
  let upperSource := restrictL2 (Ω := innerUpper) extended
  have hupper : (extended : SpatialPoint → ℝ) =ᵐ[volume.restrict innerUpper]
      (extendL2 hinner upperSource : SpatialPoint → ℝ) := by
    filter_upwards [coeFn_restrictL2 (Ω := innerUpper) extended,
      ae_restrict_of_ae (coeFn_extendL2 hinner upperSource), ae_restrict_mem hinner]
      with point hrestrict hextend hpoint
    rw [hextend, indicator_of_mem hpoint, hrestrict]
  have hrestrictedSource : (extendedSource : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) innerRadius)]
        signedExtension normal (-1) (extended : SpatialPoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hradii) hsource
  exact (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
    (ball_subset_ball hradii) extendedSource).trans
      (Filter.EventuallyEq.trans hrestrictedSource
        (signedExtension_congr_on_upper_halfBall normal (-1) innerRadius hupper))

theorem exists_upper_third_of_directional_source
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    {radius middleRadius : ℝ} (hradius : 0 ≤ radius) (hradii : radius < middleRadius)
    (coefficients : BoundaryThirdDerivativeCoefficients operator (0 : SpatialPoint) radius middleRadius)
    (function source : L2D (ball (0 : SpatialPoint) middleRadius))
    (gradient : SpatialIndex → L2D (ball (0 : SpatialPoint) middleRadius))
    (hessian : SpatialIndex → SpatialIndex → L2D (ball (0 : SpatialPoint) middleRadius))
    (hgradient : ∀ direction, HasWeakDerivOn (ball (0 : SpatialPoint) middleRadius)
      direction function (gradient direction))
    (hhessian : ∀ first second, HasWeakDerivOn (ball (0 : SpatialPoint) middleRadius)
      first (gradient second) (hessian first second))
    (hsourceTangential : ∀ direction : SpatialIndex, direction ≠ 0 →
      ∃ derivative : L2D (ball (0 : SpatialPoint) middleRadius),
        HasWeakDerivOn (ball (0 : SpatialPoint) middleRadius) direction source derivative)
    (hsourceNormal : ∃ derivative : L2D (openUpperHalfBall 0 (0 : SpatialPoint) radius),
      HasWeakDerivOn (openUpperHalfBall 0 (0 : SpatialPoint) radius) 0
        (restrictL2 (Ω := openUpperHalfBall 0 (0 : SpatialPoint) radius)
          (extendL2 isOpen_ball.measurableSet source)) derivative)
    (hsolution : LocalWeakSol (ball (0 : SpatialPoint) middleRadius)
      operator.a operator.b operator.c source function (fun direction => gradient direction)) :
    ∃ third : SpatialIndex → SpatialIndex → SpatialIndex →
        L2D (openUpperHalfBall 0 (0 : SpatialPoint) radius),
      ∀ first second, HasWeakGradOn (openUpperHalfBall 0 (0 : SpatialPoint) radius)
        (restrictL2 (Ω := openUpperHalfBall 0 (0 : SpatialPoint) radius)
          (extendL2 isOpen_ball.measurableSet (hessian first second)))
        (fun direction => (third first second direction : SpatialPoint → ℝ)) := by
  classical
  let upper := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) radius
  have hupperOpen : IsOpen upper := isOpen_openUpperHalfBall 0 0 radius
  have hupperBall : upper ⊆ ball (0 : SpatialPoint) radius := inter_subset_left
  have hupperMiddle : upper ⊆ ball (0 : SpatialPoint) middleRadius :=
    hupperBall.trans (ball_subset_ball hradii.le)
  have hupperCompact : upper ⊆ closedBall (0 : SpatialPoint) radius :=
    hupperBall.trans ball_subset_closedBall
  let restrictUpper : L2D (ball (0 : SpatialPoint) middleRadius) → L2D upper :=
    fun value => restrictL2 (Ω := upper) (extendL2 isOpen_ball.measurableSet value)
  let hessianUpper : SpatialIndex → SpatialIndex → L2D upper :=
    fun first second => restrictUpper (hessian first second)
  have hrestrictRep (value : L2D (ball (0 : SpatialPoint) middleRadius)) :
      (restrictUpper value : SpatialPoint → ℝ) =ᵐ[volume.restrict upper] value :=
    coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet hupperOpen.measurableSet
      hupperMiddle value
  have hhessianUpper (first second : SpatialIndex) : HasWeakDerivOn upper first
      (restrictUpper (gradient second)) (hessianUpper first second) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet hupperOpen.measurableSet
      hupperMiddle first (hhessian first second)
  have hsymmetry := weak_hessian_symmetric_on_open isOpen_ball function gradient hessian hgradient hhessian
  have hsymmetryUpper (first second : SpatialIndex) :
      hessianUpper first second = hessianUpper second first := by
    dsimp only [hessianUpper]
    rw [hsymmetry first second]
  have hmixed (direction : SpatialIndex) (hdirection : direction ≠ 0)
      (first last : SpatialIndex) : ∃ derivative : L2D upper,
      HasWeakDerivOn upper last (hessianUpper first direction) derivative ∧
      HasWeakDerivOn upper direction (hessianUpper first last) derivative := by
    obtain ⟨sourceDerivative, hsourceDerivative⟩ := hsourceTangential direction hdirection
    obtain ⟨_constant, _hconstant, hestimate⟩ := exists_directional_third_weak_derivatives_on_compact
      operator hoperator htransport hzeroth isOpen_ball (isCompact_closedBall (0 : SpatialPoint) radius)
      (closedBall_subset_ball hradii) coefficients.firstBound coefficients.secondBound
    obtain ⟨derivative, hderivative, _hbound⟩ := hestimate direction
      (coefficients.firstCoefficient direction) (coefficients.secondCoefficient direction)
      (coefficients.firstCoefficient_eq direction hdirection)
      (coefficients.coefficientPair direction hdirection)
      (coefficients.firstCoefficient_bound direction hdirection)
      (coefficients.secondCoefficient_bound direction hdirection)
      function gradient hessian source sourceDerivative hgradient hhessian hsourceDerivative hsolution first last
    have hcompactRep :
        (restrictL2 (Ω := closedBall (0 : SpatialPoint) radius)
          (extendL2 isOpen_ball.measurableSet (hessian first direction)) : SpatialPoint → ℝ)
          =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)] hessian first direction :=
      ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall
        (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet
          isClosed_closedBall.measurableSet (closedBall_subset_ball hradii) _)
    have hlast := weakDerivativeOn_restrict_of_ae_eq ball_subset_closedBall last hcompactRep hderivative
    have hballSubset : ball (0 : SpatialPoint) radius ⊆ ball (0 : SpatialPoint) middleRadius :=
      ball_subset_ball hradii.le
    have hdirectionGradient := weakDerivativeOn_restrict_of_ae_eq hballSubset direction
      (Filter.EventuallyEq.rfl : (gradient first : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)] gradient first)
      (hhessian direction first)
    have hlastGradient := weakDerivativeOn_restrict_of_ae_eq hballSubset last
      (Filter.EventuallyEq.rfl : (gradient first : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)] gradient first)
      (hhessian last first)
    have hdirectionGradient' : HasWeakDerivAlong volume (EuclideanSpace.single direction 1)
        (ball (0 : SpatialPoint) radius) (gradient first : SpatialPoint → ℝ)
        (hessian first direction : SpatialPoint → ℝ) := by
      simpa only [hsymmetry direction first] using hdirectionGradient
    have hlastGradient' : HasWeakDerivAlong volume (EuclideanSpace.single last 1)
        (ball (0 : SpatialPoint) radius) (gradient first : SpatialPoint → ℝ)
        (hessian first last : SpatialPoint → ℝ) := by
      simpa only [hsymmetry last first] using hlastGradient
    have htangent := hasWeakDerivAlong_commute_of_second direction last
      hdirectionGradient' hlastGradient' hlast
    let upperDerivative : L2D upper := restrictL2 (Ω := upper)
      (extendL2 isClosed_closedBall.measurableSet derivative)
    have hderivativeRep : (upperDerivative : SpatialPoint → ℝ) =ᵐ[volume.restrict upper] derivative :=
      coeFn_restrictL2_extendL2_of_subset isClosed_closedBall.measurableSet
        hupperOpen.measurableSet hupperCompact derivative
    exact ⟨upperDerivative,
      weakDerivOn_of_hasWeakDerivAlong hupperBall last (hrestrictRep _) hderivativeRep hlast,
      weakDerivOn_of_hasWeakDerivAlong hupperBall direction (hrestrictRep _) hderivativeRep htangent⟩
  choose mixed hmixedLast hmixedDirection using hmixed
  have hnormalMixed (first second : SpatialIndex) (hpair : (first, second) ≠ (0, 0)) :
      ∃ derivative : L2D upper, HasWeakDerivOn upper 0 (hessianUpper first second) derivative := by
    by_cases hsecond : second = 0
    · subst second
      have hfirst : first ≠ 0 := by
        intro hfirst
        exact hpair (by rw [hfirst])
      refine ⟨mixed first hfirst 0 0, ?_⟩
      simpa only [hsymmetryUpper 0 first] using hmixedLast first hfirst 0 0
    · exact ⟨mixed second hsecond first 0, hmixedLast second hsecond first 0⟩
  choose normalMixed hnormalMixedWeak using hnormalMixed
  have hswapped (pair : {pair : SpatialIndex × SpatialIndex // pair ≠ (0, 0)}) :
      (pair.val.2, pair.val.1) ≠ (0, 0) := by
    intro hequal
    apply pair.property
    apply Prod.ext
    · exact congrArg Prod.snd hequal
    · exact congrArg Prod.fst hequal
  obtain ⟨sourceNormal, hsourceNormal⟩ := hsourceNormal
  let normalDerivatives : NormalRecoveryTerm (0 : SpatialIndex) → L2D upper
    | Sum.inl _ => sourceNormal
    | Sum.inr (Sum.inl pair) => hessianUpper 0 pair.1
    | Sum.inr (Sum.inr pair) => normalMixed pair.val.2 pair.val.1 (hswapped pair)
  have hnormalGradient (pair : SpatialIndex × SpatialIndex) : HasWeakDerivOn upper 0
      (restrictUpper (gradient pair.1)) (normalDerivatives (Sum.inr (Sum.inl pair))) :=
    hhessianUpper 0 pair.1
  have hnormalHessian (pair : {pair : SpatialIndex × SpatialIndex // pair ≠ (0, 0)}) :
      HasWeakDerivOn upper 0 (hessianUpper pair.val.2 pair.val.1)
        (normalDerivatives (Sum.inr (Sum.inr pair))) :=
    hnormalMixedWeak pair.val.2 pair.val.1 (hswapped pair)
  have hsolutionUpper : LocalWeakSol upper operator.a operator.b operator.c
      (restrictUpper source) (restrictUpper function) (fun index => restrictUpper (gradient index)) :=
    localWeakSol_restrictL2 isOpen_ball.measurableSet hupperOpen.measurableSet hupperMiddle
      operator function source gradient hsolution
  have hsolutionZero : LocalWeakSol upper operator.a (fun _ _ => 0) (fun _ => 0)
      (restrictUpper source) (restrictUpper function) (fun index => restrictUpper (gradient index)) := by
    simpa only [htransport, hzeroth] using hsolutionUpper
  have hequation := weak_equation_expanded_ae hupperOpen operator hoperator
    (restrictUpper function) (restrictUpper source) (fun index => restrictUpper (gradient index))
    hessianUpper hhessianUpper hsolutionZero
  obtain ⟨normalThird, hnormalThird, _hrepresentation, _hbound⟩ :=
    exists_pure_normal_third_derivative_of_expanded_equation_on_upperHalfBall 0 (0 : SpatialPoint)
      (by simp) radius hradius
      (fun row column point => operator.a point row column)
      (fun row column => coeffDa operator.toEllipticCoeff column row column)
      coefficients.diagonal_contDiff coefficients.ellipticity coefficients.normalBound
      coefficients.ellipticity_pos coefficients.diagonal_positive coefficients.diagonal_derivative_bound
      (restrictUpper source) (fun index => restrictUpper (gradient index)) hessianUpper
      coefficients.normalWeights coefficients.normalWeightDerivatives
      coefficients.normalWeightBounds coefficients.normalDerivativeBounds
      coefficients.normalWeightPair coefficients.normalWeights_bound coefficients.normalWeightDerivatives_bound
      coefficients.sourceWeight_eq coefficients.gradientWeight_eq coefficients.hessianWeight_eq
      normalDerivatives hsourceNormal hnormalGradient hnormalHessian hequation
  have hall (first second direction : SpatialIndex) :
      ∃ derivative : L2D upper, HasWeakDerivOn upper direction (hessianUpper first second) derivative := by
    by_cases hdirection : direction = 0
    · subst direction
      by_cases hpair : (first, second) = (0, 0)
      · have hfirst : first = 0 := congrArg Prod.fst hpair
        have hsecond : second = 0 := congrArg Prod.snd hpair
        subst first
        subst second
        exact ⟨normalThird, hnormalThird⟩
      · exact ⟨normalMixed first second hpair, hnormalMixedWeak first second hpair⟩
    · exact ⟨mixed direction hdirection first second, hmixedDirection direction hdirection first second⟩
  choose third hthird using hall
  refine ⟨third, ?_⟩
  intro first second test htest hsupport hsubset direction
  exact hthird first second direction test htest hsupport hsubset

theorem exists_upper_H3_of_odd_solution
    {radius middleRadius outerRadius : ℝ} (hradius : 0 < radius)
    (hinner : radius < middleRadius) (houter : middleRadius < outerRadius)
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (coefficients : BoundaryThirdDerivativeCoefficients operator (0 : SpatialPoint) radius middleRadius)
    (solution : H1amb (ball (0 : SpatialPoint) outerRadius))
    (source : L2D (ball (0 : SpatialPoint) outerRadius))
    (hsolution : IsLocalWeakSolution operator (ball (0 : SpatialPoint) outerRadius) solution source)
    (upperSource : L2D (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius))
    (sourceGradient : SpatialIndex → L2D (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius))
    (hsourceGradient : ∀ direction, HasWeakDerivOn (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius)
      direction upperSource (sourceGradient direction))
    (hsource : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) outerRadius)]
      signedExtension 0 (-1)
        (extendL2 (isOpen_openUpperHalfBall 0 (0 : SpatialPoint) outerRadius).measurableSet upperSource)) :
    ∃ upperValue : L2D (openUpperHalfBall 0 (0 : SpatialPoint) radius),
      Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall 0 (0 : SpatialPoint) radius) 3 upperValue) ∧
      ((upperValue : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)]
        (solution 0 : SpatialPoint → ℝ)) := by
  classical
  let whole := ball (0 : SpatialPoint) middleRadius
  let upper := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) radius
  let middleUpper := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) middleRadius
  let outerUpper := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) outerRadius
  let restrictMiddle := BoundaryHigherRegularity.restrictBall (0 : SpatialPoint) outerRadius middleRadius
  let middleValue := restrictMiddle (solution 0)
  let middleSource := restrictMiddle source
  let middleGradient := fun direction : SpatialIndex => restrictMiddle (solution direction.succ)
  obtain ⟨hessian, hhessian, hmiddleSolution, _hmiddleH2⟩ :=
    BoundaryHigherRegularity.exists_inner_ball_H2 operator hoperator (0 : SpatialPoint) houter
      solution source hsolution
  have hmiddleGradient (direction : SpatialIndex) : HasWeakDerivOn whole direction middleValue
      (middleGradient direction) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet
      (ball_subset_ball houter.le) direction (hasWeakDerivOn_of_mem_W12 hsolution.1 direction)
  have hmiddleWeak : LocalWeakSol whole operator.a operator.b operator.c middleSource middleValue
      (fun direction => middleGradient direction) :=
    (isLocalWeakSolution_iff_localWeakSol operator hmiddleSolution.1
      (u := (middleValue : SpatialPoint → ℝ)) (f := (middleSource : SpatialPoint → ℝ))
      (G := fun direction => (middleGradient direction : SpatialPoint → ℝ))
      Filter.EventuallyEq.rfl (fun _ => Filter.EventuallyEq.rfl) Filter.EventuallyEq.rfl).mp hmiddleSolution
  have hmiddleUpperMeasurable : MeasurableSet middleUpper :=
    (isOpen_openUpperHalfBall 0 (0 : SpatialPoint) middleRadius).measurableSet
  have houterUpperMeasurable : MeasurableSet outerUpper :=
    (isOpen_openUpperHalfBall 0 (0 : SpatialPoint) outerRadius).measurableSet
  have hupperMeasurable : MeasurableSet upper :=
    (isOpen_openUpperHalfBall 0 (0 : SpatialPoint) radius).measurableSet
  have hmiddleUpperSubset : middleUpper ⊆ outerUpper :=
    inter_subset_inter_left _ (ball_subset_ball houter.le)
  have hupperSubset : upper ⊆ outerUpper :=
    inter_subset_inter_left _ (ball_subset_ball (hinner.trans houter).le)
  have hupperMiddle : upper ⊆ whole := inter_subset_left.trans (ball_subset_ball hinner.le)
  let middleUpperSource := restrictL2 (Ω := middleUpper) (extendL2 houterUpperMeasurable upperSource)
  let middleUpperDerivative := fun direction : SpatialIndex =>
    restrictL2 (Ω := middleUpper) (extendL2 houterUpperMeasurable (sourceGradient direction))
  have hmiddleUpperDerivative (direction : SpatialIndex) :
      HasWeakDerivOn middleUpper direction middleUpperSource (middleUpperDerivative direction) :=
    hasWeakDerivOn_restrictL2 houterUpperMeasurable hmiddleUpperMeasurable
      hmiddleUpperSubset direction (hsourceGradient direction)
  have hmiddleSource : (middleSource : SpatialPoint → ℝ) =ᵐ[volume.restrict whole]
      signedExtension 0 (-1) (extendL2 hmiddleUpperMeasurable middleUpperSource) :=
    restricted_odd_source_representation 0 houter.le upperSource source hsource
  have hsourceTangential : ∀ direction : SpatialIndex, direction ≠ 0 →
      ∃ derivative : L2D whole, HasWeakDerivOn whole direction middleSource derivative := by
    intro direction hdirection
    obtain ⟨derivative, hderivative, _hrep⟩ := exists_tangential_weakDerivative_of_odd_source
      0 direction hdirection middleRadius middleUpperSource (middleUpperDerivative direction)
      (hmiddleUpperDerivative direction) middleSource hmiddleSource
    exact ⟨derivative, hderivative⟩
  let upperSourceRestricted := restrictL2 (Ω := upper) (extendL2 houterUpperMeasurable upperSource)
  let upperNormalDerivative := restrictL2 (Ω := upper)
    (extendL2 houterUpperMeasurable (sourceGradient 0))
  let restrictedMiddleSource := restrictL2 (Ω := upper) (extendL2 isOpen_ball.measurableSet middleSource)
  have hsourceUpperRep : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict outerUpper] upperSource := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hsource,
      ae_restrict_of_ae (coeFn_extendL2 houterUpperMeasurable upperSource),
      ae_restrict_mem houterUpperMeasurable] with point hreflect hextend hpoint
    rw [hreflect, signedExtension_of_nonneg 0 (-1) _ (show 0 < point 0 from hpoint.2).le,
      hextend, indicator_of_mem hpoint]
  have hsourceRestrictedEq : restrictedMiddleSource = upperSourceRestricted := by
    apply Lp.ext
    have hmiddleSourceRep : (middleSource : SpatialPoint → ℝ) =ᵐ[volume.restrict upper]
        (source : SpatialPoint → ℝ) :=
      ae_restrict_of_ae_restrict_of_subset hupperMiddle
        (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
          (ball_subset_ball houter.le) source)
    have hupperSourceRep : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict upper]
        (upperSource : SpatialPoint → ℝ) :=
      ae_restrict_of_ae_restrict_of_subset hupperSubset hsourceUpperRep
    have hupperRestrictedRep : (upperSource : SpatialPoint → ℝ) =ᵐ[volume.restrict upper]
        (upperSourceRestricted : SpatialPoint → ℝ) :=
      (coeFn_restrictL2_extendL2_of_subset houterUpperMeasurable hupperMeasurable
        hupperSubset upperSource).symm
    exact (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet hupperMeasurable hupperMiddle
      middleSource).trans
      (Filter.EventuallyEq.trans hmiddleSourceRep
        (Filter.EventuallyEq.trans hupperSourceRep hupperRestrictedRep))
  have hnormal : HasWeakDerivOn upper 0 restrictedMiddleSource upperNormalDerivative := by
    rw [hsourceRestrictedEq]
    exact hasWeakDerivOn_restrictL2 houterUpperMeasurable hupperMeasurable
      hupperSubset 0 (hsourceGradient 0)
  obtain ⟨third, hthird⟩ := exists_upper_third_of_directional_source operator hoperator
    htransport hzeroth hradius.le hinner coefficients middleValue middleSource middleGradient hessian
    hmiddleGradient hhessian hsourceTangential ⟨upperNormalDerivative, hnormal⟩ hmiddleWeak
  let upperValue := restrictL2 (Ω := upper) (extendL2 isOpen_ball.measurableSet middleValue)
  let upperGradient := fun direction : SpatialIndex =>
    restrictL2 (Ω := upper) (extendL2 isOpen_ball.measurableSet (middleGradient direction))
  let upperHessian := fun first second : SpatialIndex =>
    restrictL2 (Ω := upper) (extendL2 isOpen_ball.measurableSet (hessian first second))
  have hfirst (direction : SpatialIndex) : HasWeakDerivOn upper direction upperValue (upperGradient direction) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet hupperMeasurable hupperMiddle
      direction (hmiddleGradient direction)
  have hsecond (first second : SpatialIndex) : HasWeakDerivOn upper first
      (upperGradient second) (upperHessian first second) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet hupperMeasurable hupperMiddle
      first (hhessian first second)
  let secondFamily (first second : SpatialIndex) : HasIteratedWeakDerivOn upper 1 (upperHessian first second) :=
    HasIteratedWeakDerivOn.ofDeriv (fun direction => by
      intro test htest hsupport hsubset
      exact hthird first second test htest hsupport hsubset direction)
      (fun direction => HasIteratedWeakDerivOn.zero (third first second direction))
  let firstFamily (second : SpatialIndex) : HasIteratedWeakDerivOn upper 2 (upperGradient second) :=
    HasIteratedWeakDerivOn.ofDeriv (fun first => hsecond first second) (fun first => secondFamily first second)
  refine ⟨upperValue, ⟨HasIteratedWeakDerivOn.ofDeriv hfirst firstFamily⟩, ?_⟩
  exact (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet hupperMeasurable hupperMiddle
    middleValue).trans (ae_restrict_of_ae_restrict_of_subset hupperMiddle
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
        (ball_subset_ball houter.le) (solution 0)))

theorem odd_reflection_upper_H3_of_H01
    {radius middleRadius outerRadius : ℝ} (hradius : 0 < radius)
    (hinner : radius < middleRadius) (houter : middleRadius < outerRadius)
    (matrix : TensorField) (operator : FullEllipticOp 3)
    (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (hprincipal : operator.a = reflectedMatrix 0 matrix)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (coefficients : BoundaryThirdDerivativeCoefficients operator (0 : SpatialPoint) radius middleRadius)
    (graph : H1amb (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius))
    (hgraph : graph ∈ H01 (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius))
    (source : L2D (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius))
    (sourceGradient : SpatialIndex → L2D (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius))
    (hsourceGradient : ∀ direction, HasWeakDerivOn (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius)
      direction source (sourceGradient direction))
    (hlocal : ∀ test : SpatialPoint → ℝ,
      IsTestFn (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius) test →
        (∑ column, ∫ point in openUpperHalfBall 0 (0 : SpatialPoint) outerRadius,
          (∑ row, matrix point row column * graph row.succ point) * partialD column test point) =
          ∫ point in openUpperHalfBall 0 (0 : SpatialPoint) outerRadius, source point * test point) :
    ∃ upperValue : L2D (openUpperHalfBall 0 (0 : SpatialPoint) radius),
      Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall 0 (0 : SpatialPoint) radius) 3 upperValue) ∧
      ((upperValue : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)]
        (graph 0 : SpatialPoint → ℝ)) := by
  obtain ⟨_constant, _hconstant, hH2⟩ :=
    odd_reflection_H2_of_H01 0 hradius (hinner.trans houter) matrix operator hoperator
      hprincipal htransport hzeroth
  obtain ⟨extension, extendedSource, hsolution, hvalue, _hgradient, hsource, _hsecond⟩ :=
    hH2 graph hgraph source hlocal
  obtain ⟨upperValue, hregular, hvalueRep⟩ := exists_upper_H3_of_odd_solution
    hradius hinner houter operator hoperator htransport hzeroth coefficients extension extendedSource
    hsolution source sourceGradient hsourceGradient hsource
  have hupperOuter : openUpperHalfBall 0 (0 : SpatialPoint) radius ⊆ ball (0 : SpatialPoint) outerRadius :=
    inter_subset_left.trans (ball_subset_ball (hinner.trans houter).le)
  have hupperSubset : openUpperHalfBall 0 (0 : SpatialPoint) radius ⊆
      openUpperHalfBall 0 (0 : SpatialPoint) outerRadius :=
    inter_subset_inter_left _ (ball_subset_ball (hinner.trans houter).le)
  refine ⟨upperValue, hregular, hvalueRep.trans ?_⟩
  have hupperValue : (extension 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)]
        oddScalar 0 (extendL2
          (isOpen_openUpperHalfBall 0 (0 : SpatialPoint) outerRadius).measurableSet (graph 0)) :=
    ae_restrict_of_ae_restrict_of_subset hupperOuter hvalue
  have hupperOriginal : oddScalar 0 (extendL2
      (isOpen_openUpperHalfBall 0 (0 : SpatialPoint) outerRadius).measurableSet (graph 0))
      =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)]
        (graph 0 : SpatialPoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset hupperSubset
      (oddScalar_zeroExtension_ae_on_upper
        (isOpen_openUpperHalfBall 0 (0 : SpatialPoint) outerRadius).measurableSet 0
        (fun _ hpoint => hpoint.2) (graph 0))
  exact Filter.EventuallyEq.trans hupperValue hupperOriginal

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
