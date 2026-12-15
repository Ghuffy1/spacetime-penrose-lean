module

public import JSPPenrose.BoundaryThirdDerivatives
public import JSPPenrose.BoundaryScalarFirstJet
public import JSPPenrose.ScalarH3FirstJetBound

/-!
Interior first-jet estimates from an actual H1 weak solution and an H1
source. The Hessian is obtained by the Lipschitz H2 estimate, and the
third weak derivatives by applying the differentiated estimate in each
coordinate direction. All constants precede the scalar and its L2 bound.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open BoundaryH3

structure InteriorFirstJetCoefficients
    (operator : FullEllipticOp 3) (base : SpatialPoint) (middleRadius : ℝ) where
  firstCoefficient : SpatialIndex → SpatialIndex → SpatialIndex → SpatialPoint → ℝ
  secondCoefficient : SpatialIndex → SpatialIndex → SpatialIndex → SpatialPoint → ℝ
  firstBound : ℝ
  secondBound : ℝ
  firstBound_nonneg : 0 ≤ firstBound
  secondBound_nonneg : 0 ≤ secondBound
  firstCoefficient_eq : ∀ direction row column,
    coeffDa operator.toEllipticCoeff direction row column
      =ᵐ[volume.restrict (ball base middleRadius)] firstCoefficient direction row column
  coefficientPair : ∀ direction row column,
    WeakBddPair column (firstCoefficient direction row column)
      (secondCoefficient direction row column)
  firstCoefficient_bound : ∀ direction row column,
    ∀ᵐ point ∂volume, |firstCoefficient direction row column point| ≤ firstBound
  secondCoefficient_bound : ∀ direction row column,
    ∀ᵐ point ∂volume, |secondCoefficient direction row column point| ≤ secondBound

theorem exists_uniform_interior_third_derivatives
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (base : SpatialPoint) {radius middleRadius outerRadius : ℝ}
    (hinner : radius < middleRadius) (houter : middleRadius < outerRadius)
    (coefficients : InteriorFirstJetCoefficients operator base middleRadius) :
    ∃ constant ≥ (0 : ℝ), ∀ (function source : L2D (ball base outerRadius))
      (gradient sourceGradient : SpatialIndex → L2D (ball base outerRadius)) (bound : ℝ),
      0 ≤ bound →
      (∀ index, HasWeakDerivOn (ball base outerRadius) index function (gradient index)) →
      (∀ index, HasWeakDerivOn (ball base outerRadius) index source (sourceGradient index)) →
      LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c source function
        (fun index => gradient index) →
      ‖source‖ + ‖function‖ ≤ bound →
      (∀ index, ‖gradient index‖ ≤ bound) →
      (∀ index, ‖sourceGradient index‖ ≤ bound) →
      ∃ hessian : SpatialIndex → SpatialIndex → L2D (ball base radius),
        ∃ third : SpatialIndex → SpatialIndex → SpatialIndex → L2D (ball base radius),
          (∀ first second, HasWeakDerivOn (ball base radius) first
            (restrictL2 (Ω := ball base radius) (extendL2 isOpen_ball.measurableSet (gradient second)))
            (hessian first second)) ∧
          (∀ first second, HasWeakGradOn (ball base radius) (hessian first second)
            (fun direction => (third first second direction : SpatialPoint → ℝ))) ∧
          (∀ first second, ‖hessian first second‖ ≤ constant * bound) ∧
          (∀ first second direction, ‖third first second direction‖ ≤ constant * bound) := by
  classical
  have hcompactOuter : closedBall base middleRadius ⊆ ball base outerRadius := closedBall_subset_ball houter
  have hmiddleOuter : ball base middleRadius ⊆ ball base outerRadius := ball_subset_ball houter.le
  have hmiddleCompact : ball base middleRadius ⊆ closedBall base middleRadius := ball_subset_closedBall
  have hinnerMiddle : ball base radius ⊆ ball base middleRadius := ball_subset_ball hinner.le
  have hinnerCompact : ball base radius ⊆ closedBall base radius := ball_subset_closedBall
  have hcompactMeasurable := (isCompact_closedBall base middleRadius).isClosed.measurableSet
  have hinnerMeasurable := (isCompact_closedBall base radius).isClosed.measurableSet
  obtain ⟨h2Constant, h2Nonnegative, h2Estimate⟩ :=
    interior_H2_estimate_W12_of_isLipCoeff (n := 2) operator isOpen_ball hoperator
      (isCompact_closedBall base middleRadius) hcompactOuter
  obtain ⟨h3Constant, h3Nonnegative, h3Estimate⟩ :=
    exists_uniform_directional_third_weak_derivatives_on_ball operator hoperator htransport hzeroth
      base hinner coefficients.firstBound coefficients.secondBound
      coefficients.firstBound_nonneg coefficients.secondBound_nonneg
  let constant := (1 + h3Constant) * (1 + h2Constant)
  have hconstant : 0 ≤ constant := mul_nonneg (by linarith) (by linarith)
  refine ⟨constant, hconstant, ?_⟩
  intro function source gradient sourceGradient bound hbound hgradient hsourceGradient hsolution
    hvalueBound hgradientBound hsourceGradientBound
  let U : H1amb (ball base outerRadius) := WithLp.toLp 2 (Fin.cons function gradient)
  have hweakGradient : HasWeakGradOn (ball base outerRadius) function (fun index => gradient index) := by
    intro test htest hsupport hsubset index
    exact hgradient index test htest hsupport hsubset
  have hpackage := isLocalWeakSolution_of_localWeakSol operator (Lp.memLp function)
    (fun index => Lp.memLp (gradient index)) (Lp.memLp source) hweakGradient hsolution
  have hsame (value : L2D (ball base outerRadius)) : (Lp.memLp value).toLp value = value :=
    Lp.ext (Lp.memLp value).coeFn_toLp
  have hlocal : IsLocalWeakSolution operator (ball base outerRadius) U source := by
    simpa only [hsame] using hpackage
  have h2 (first second : SpatialIndex) : ∃ value : L2D (closedBall base middleRadius),
      HasWeakDerivOn (closedBall base middleRadius) first
        (restrictL2 (Ω := closedBall base middleRadius)
          (extendL2 isOpen_ball.measurableSet (gradient second))) value ∧
      ‖value‖ ≤ h2Constant * bound := by
    obtain ⟨value, hweak, hnorm⟩ := h2Estimate U source hlocal first second
    have hcomponent : U second.succ = gradient second := rfl
    have hzero : U 0 = function := rfl
    refine ⟨value, ?_, ?_⟩
    · simpa only [hcomponent] using hweak
    · have hvalueNorm : ‖value‖ ≤ h2Constant * (‖source‖ + ‖function‖) := by
        simpa only [hzero] using hnorm
      exact hvalueNorm.trans (mul_le_mul_of_nonneg_left hvalueBound h2Nonnegative)
  choose hessianCompact hhessianCompact hhessianCompactBound using h2
  let restrictMiddle : L2D (ball base outerRadius) → L2D (ball base middleRadius) :=
    fun value => restrictL2 (Ω := ball base middleRadius) (extendL2 isOpen_ball.measurableSet value)
  let hessianMiddle : SpatialIndex → SpatialIndex → L2D (ball base middleRadius) :=
    fun first second => restrictL2 (Ω := ball base middleRadius)
      (extendL2 hcompactMeasurable (hessianCompact first second))
  have hmiddleGradient (index : SpatialIndex) : HasWeakDerivOn (ball base middleRadius) index
      (restrictMiddle function) (restrictMiddle (gradient index)) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet
      hmiddleOuter index (hgradient index)
  have hmiddleSourceGradient (index : SpatialIndex) : HasWeakDerivOn (ball base middleRadius) index
      (restrictMiddle source) (restrictMiddle (sourceGradient index)) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet
      hmiddleOuter index (hsourceGradient index)
  have hmiddleHessian (first second : SpatialIndex) : HasWeakDerivOn (ball base middleRadius) first
      (restrictMiddle (gradient second)) (hessianMiddle first second) := by
    have h := hasWeakDerivOn_restrictL2 hcompactMeasurable isOpen_ball.measurableSet
      hmiddleCompact first (hhessianCompact first second)
    change HasWeakDerivOn (ball base middleRadius) first
      (restrictL2 (Ω := ball base middleRadius) (extendL2 hcompactMeasurable
        (restrictL2 (Ω := closedBall base middleRadius)
          (extendL2 isOpen_ball.measurableSet (gradient second))))) (hessianMiddle first second) at h
    rw [restrictL2_extendL2_trans isOpen_ball.measurableSet hcompactMeasurable
      isOpen_ball.measurableSet hmiddleCompact hcompactOuter] at h
    exact h
  have hmiddleSolution : LocalWeakSol (ball base middleRadius) operator.a operator.b operator.c
      (restrictMiddle source) (restrictMiddle function) (fun index => restrictMiddle (gradient index)) :=
    localWeakSol_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet hmiddleOuter
      operator function source gradient hsolution
  let middleBound := (1 + h2Constant) * bound
  have hmiddleBound : 0 ≤ middleBound := mul_nonneg (by linarith) hbound
  have hboundMiddle : bound ≤ middleBound := by dsimp [middleBound]; nlinarith
  have hmiddleNorm (value : L2D (ball base outerRadius)) (hvalue : ‖value‖ ≤ bound) :
      ‖restrictMiddle value‖ ≤ middleBound :=
    ((norm_restrictL2_extendL2_le isOpen_ball.measurableSet value).trans hvalue).trans hboundMiddle
  have hmiddleHessianBound (first second : SpatialIndex) : ‖hessianMiddle first second‖ ≤ middleBound :=
    ((norm_restrictL2_extendL2_le hcompactMeasurable (hessianCompact first second)).trans
      (hhessianCompactBound first second)).trans (by dsimp [middleBound]; nlinarith)
  let hessianInner : SpatialIndex → SpatialIndex → L2D (ball base radius) :=
    fun first second => restrictL2 (Ω := ball base radius)
      (extendL2 isOpen_ball.measurableSet (hessianMiddle first second))
  have hthird (first second direction : SpatialIndex) : ∃ value : L2D (ball base radius),
      HasWeakDerivOn (ball base radius) direction (hessianInner first second) value ∧
      ‖value‖ ≤ h3Constant * middleBound := by
    obtain ⟨value, _, _, hweak, hnorm⟩ := h3Estimate direction
      (coefficients.firstCoefficient direction) (coefficients.secondCoefficient direction)
      (coefficients.firstCoefficient_eq direction) (coefficients.coefficientPair direction)
      (coefficients.firstCoefficient_bound direction) (coefficients.secondCoefficient_bound direction)
      (restrictMiddle function) (fun index => restrictMiddle (gradient index))
      hessianMiddle (restrictMiddle source) (restrictMiddle (sourceGradient direction)) middleBound
      hmiddleGradient hmiddleHessian (hmiddleSourceGradient direction) hmiddleSolution
      (fun index => hmiddleNorm _ (hgradientBound index)) hmiddleHessianBound
      (hmiddleNorm _ (hsourceGradientBound direction)) first second
    let innerValue : L2D (ball base radius) :=
      restrictL2 (Ω := ball base radius) (extendL2 hinnerMeasurable value)
    have hvalueRep : (innerValue : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)] value :=
      coeFn_restrictL2_extendL2_of_subset hinnerMeasurable isOpen_ball.measurableSet hinnerCompact value
    have hhessianRep : (hessianInner first second : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball base radius)] hessianMiddle first second :=
      coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
        hinnerMiddle (hessianMiddle first second)
    refine ⟨innerValue,
      weakDerivOn_of_hasWeakDerivAlong (Subset.rfl : ball base radius ⊆ ball base radius)
        direction hhessianRep hvalueRep hweak, ?_⟩
    exact (norm_restrictL2_extendL2_le hinnerMeasurable value).trans hnorm
  choose third hthirdWeak hthirdBound using hthird
  refine ⟨hessianInner, third, ?_, ?_, ?_, ?_⟩
  · intro first second
    have h := hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet
      hinnerMiddle first (hmiddleHessian first second)
    change HasWeakDerivOn (ball base radius) first
      (restrictL2 (Ω := ball base radius) (extendL2 isOpen_ball.measurableSet
        (restrictL2 (Ω := ball base middleRadius)
          (extendL2 isOpen_ball.measurableSet (gradient second))))) (hessianInner first second) at h
    rw [restrictL2_extendL2_trans isOpen_ball.measurableSet isOpen_ball.measurableSet
      isOpen_ball.measurableSet hinnerMiddle hmiddleOuter] at h
    exact h
  · intro first second test htest hsupport hsubset direction
    exact hthirdWeak first second direction test htest hsupport hsubset
  · intro first second
    calc
      ‖hessianInner first second‖ ≤ ‖hessianMiddle first second‖ :=
        norm_restrictL2_extendL2_le isOpen_ball.measurableSet _
      _ ≤ middleBound := hmiddleHessianBound first second
      _ ≤ constant * bound := by
        dsimp [constant, middleBound]
        nlinarith [mul_nonneg h3Nonnegative hmiddleBound]
  · intro first second direction
    exact (hthirdBound first second direction).trans (by
      dsimp [constant, middleBound] at hmiddleBound ⊢
      nlinarith only [hmiddleBound])

theorem exists_uniform_interior_scalar_firstJet
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (base : SpatialPoint) {radius h3Radius middleRadius outerRadius : ℝ}
    (hradius : 0 < radius) (hfirst : radius < h3Radius)
    (hsecond : h3Radius < middleRadius) (hthird : middleRadius < outerRadius)
    (coefficients : InteriorFirstJetCoefficients operator base middleRadius) :
    ∃ constant ≥ (0 : ℝ), ∀ (function : SpatialPoint → ℝ),
      ContDiffOn ℝ 1 function (ball base h3Radius) →
      ∀ (functionClass source : L2D (ball base outerRadius))
        (gradient sourceGradient : SpatialIndex → L2D (ball base outerRadius)),
      (∀ index, HasWeakDerivOn (ball base outerRadius) index functionClass (gradient index)) →
      (∀ index, HasWeakDerivOn (ball base outerRadius) index source (sourceGradient index)) →
      LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c source functionClass
        (fun index => gradient index) →
      ((functionClass : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base h3Radius)] function) →
      (∀ index, (gradient index : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base h3Radius)]
        partialD index function) →
      ∀ bound : ℝ, 0 ≤ bound → ‖source‖ + ‖functionClass‖ ≤ bound →
      (∀ index, ‖gradient index‖ ≤ bound) →
      (∀ index, ‖sourceGradient index‖ ≤ bound) →
      (∀ point ∈ closedBall base radius, ‖scalarFirstJetWithin (closedBall base radius) function point‖ ≤
        constant * bound) ∧
      ∀ first ∈ closedBall base radius, ∀ last ∈ closedBall base radius,
        dist (fderivWithin ℝ function (closedBall base radius) first)
          (fderivWithin ℝ function (closedBall base radius) last) ≤
          constant * bound * dist first last ^ (1 / 2 : ℝ) := by
  obtain ⟨regularityConstant, hregularityNonnegative, hregularity⟩ :=
    exists_uniform_interior_third_derivatives operator hoperator htransport hzeroth
      base hsecond hthird coefficients
  obtain ⟨embeddingConstant, hembeddingNonnegative, hembedding⟩ :=
    exists_uniform_firstJet_bound_of_third_weak_derivatives base hradius hfirst
  refine ⟨embeddingConstant * (1 + regularityConstant), by positivity, ?_⟩
  intro function hsmooth functionClass source gradient sourceGradient hgradient hsourceGradient
    hsolution hfunctionEq hgradientEq bound hbound hvalueBound hgradientBound hsourceGradientBound
  have hinnerOuter : ball base h3Radius ⊆ ball base outerRadius := ball_subset_ball (hsecond.trans hthird).le
  let restrictInner (value : L2D (ball base outerRadius)) : L2D (ball base h3Radius) :=
    restrictL2 (Ω := ball base h3Radius) (extendL2 isOpen_ball.measurableSet value)
  have hrestrictEq (value : L2D (ball base outerRadius)) :
      (restrictInner value : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base h3Radius)] value :=
    coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet hinnerOuter value
  have hrestrictNorm (value : L2D (ball base outerRadius)) : ‖restrictInner value‖ ≤ ‖value‖ :=
    norm_restrictL2_extendL2_le isOpen_ball.measurableSet value
  have hfunctionRep := (hrestrictEq functionClass).trans hfunctionEq
  have hgradientRep (index : SpatialIndex) := (hrestrictEq (gradient index)).trans (hgradientEq index)
  obtain ⟨hessian, third, hhessianWeak, hthirdWeak, hhessianBound, hthirdBound⟩ :=
    hregularity functionClass source gradient sourceGradient bound hbound hgradient hsourceGradient
      hsolution hvalueBound hgradientBound hsourceGradientBound
  have hweakFirst (index : SpatialIndex) : HasWeakGradOn (ball base h3Radius) (partialD index function)
      (fun direction => (hessian direction index : SpatialPoint → ℝ)) := by
    have hclass : HasWeakGradOn (ball base h3Radius) (restrictInner (gradient index))
        (fun direction => (hessian direction index : SpatialPoint → ℝ)) := by
      intro test htest hsupport hsubset direction
      exact hhessianWeak direction index test htest hsupport hsubset
    exact hclass.congr_ae (hgradientRep index) (fun _ => EventuallyEq.rfl)
  have hmem : MemLp function 2 (volume.restrict (ball base h3Radius)) :=
    (Lp.memLp (restrictInner functionClass)).ae_eq hfunctionRep
  have hfirstMem (index : SpatialIndex) : MemLp (partialD index function) 2 (volume.restrict (ball base h3Radius)) :=
    (Lp.memLp (restrictInner (gradient index))).ae_eq (hgradientRep index)
  let commonBound : ℝ≥0 := ⟨(1 + regularityConstant) * bound, by positivity⟩
  have hboundCommon : bound ≤ (commonBound : ℝ) := by
    change bound ≤ (1 + regularityConstant) * bound
    nlinarith [mul_nonneg hregularityNonnegative hbound]
  have hregularityCommon : regularityConstant * bound ≤ (commonBound : ℝ) := by
    change regularityConstant * bound ≤ (1 + regularityConstant) * bound
    nlinarith
  have hvalueNorm : ‖restrictInner functionClass‖ ≤ (commonBound : ℝ) :=
    (hrestrictNorm functionClass).trans
      (((le_add_of_nonneg_left (norm_nonneg source)).trans hvalueBound).trans hboundCommon)
  have hfirstNorm (index : SpatialIndex) : ‖restrictInner (gradient index)‖ ≤ (commonBound : ℝ) :=
    (hrestrictNorm (gradient index)).trans ((hgradientBound index).trans hboundCommon)
  have hvalueELp : eLpNorm function 2 (volume.restrict (ball base h3Radius)) ≤ (commonBound : ℝ≥0∞) := by
    rw [← eLpNorm_congr_ae hfunctionRep]
    exact eLpNorm_le_nnreal_of_L2_norm_bound hvalueNorm
  have hfirstELp (index : SpatialIndex) : eLpNorm (partialD index function) 2
      (volume.restrict (ball base h3Radius)) ≤ (commonBound : ℝ≥0∞) := by
    rw [← eLpNorm_congr_ae (hgradientRep index)]
    exact eLpNorm_le_nnreal_of_L2_norm_bound (hfirstNorm index)
  have hhessianELp (first second : SpatialIndex) :
      eLpNorm (hessian first second : SpatialPoint → ℝ) 2 (volume.restrict (ball base h3Radius)) ≤
        (commonBound : ℝ≥0∞) :=
    eLpNorm_le_nnreal_of_L2_norm_bound ((hhessianBound first second).trans hregularityCommon)
  have hthirdELp (first second direction : SpatialIndex) :
      eLpNorm (third first second direction : SpatialPoint → ℝ) 2 (volume.restrict (ball base h3Radius)) ≤
        (commonBound : ℝ≥0∞) :=
    eLpNorm_le_nnreal_of_L2_norm_bound ((hthirdBound first second direction).trans hregularityCommon)
  have hfirstJet := hembedding function hsmooth
    (fun first second => (hessian second first : SpatialPoint → ℝ))
    (fun first second direction => (third second first direction : SpatialPoint → ℝ))
    hweakFirst (fun first second => hthirdWeak second first) hmem hfirstMem
    (fun first second => Lp.memLp (hessian second first))
    (fun first second direction => Lp.memLp (third second first direction))
    commonBound hvalueELp hfirstELp (fun first second => hhessianELp second first)
    (fun first second direction => hthirdELp second first direction)
  constructor
  · intro point hpoint
    have h := hfirstJet.1 point hpoint
    change ‖scalarFirstJetWithin (closedBall base radius) function point‖ ≤
      embeddingConstant * ((1 + regularityConstant) * bound) at h
    simpa only [mul_assoc] using h
  · intro first hfirstPoint last hlastPoint
    have h := hfirstJet.2 first hfirstPoint last hlastPoint
    change dist (fderivWithin ℝ function (closedBall base radius) first)
        (fderivWithin ℝ function (closedBall base radius) last) ≤
      embeddingConstant * ((1 + regularityConstant) * bound) * dist first last ^ (1 / 2 : ℝ) at h
    simpa only [mul_assoc] using h

end

end JSPPenrose
