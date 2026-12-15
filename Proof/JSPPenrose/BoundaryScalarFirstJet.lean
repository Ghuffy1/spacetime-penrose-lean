module

public import JSPPenrose.BoundaryThirdDerivatives
public import JSPPenrose.ScalarHalfBallFirstJetBound

/-!
The actual reflected weak scalar equation and its H1 source give a
uniform first-jet bound on a smaller closed upper half-ball. The
Hessian and third-derivative fields come from the boundary regularity
theorem and are identified with the original C1-within scalar through
the supplied almost-everywhere value and gradient identities.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open NeumannReflection BoundaryH3

theorem eLpNorm_le_nnreal_of_L2_norm_bound
    {region : Set SpatialPoint} {function : L2D region} {bound : ℝ≥0}
    (hbound : ‖function‖ ≤ (bound : ℝ)) :
    eLpNorm (function : SpatialPoint → ℝ) 2 (volume.restrict region) ≤ (bound : ℝ≥0∞) := by
  apply (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top function) ENNReal.coe_ne_top).mp
  simpa only [← Lp.norm_def, ENNReal.coe_toReal] using hbound

theorem exists_uniform_boundary_scalar_firstJet
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (base : SpatialPoint) (hbase : base 0 = 0)
    {radius h3Radius middleRadius outerRadius : ℝ}
    (hradius : 0 < radius) (hfirst : radius < h3Radius)
    (hsecond : h3Radius < middleRadius) (hthird : middleRadius < outerRadius)
    (coefficients : BoundaryThirdDerivativeCoefficients operator base h3Radius middleRadius) :
    ∃ constant ≥ (0 : ℝ), ∀ (function : SpatialPoint → ℝ),
      ContDiffOn ℝ 1 function (closedBall base h3Radius ∩ range (𝓡∂ 3)) →
      ∀ (reflectedFunction source : L2D (ball base outerRadius))
        (gradient sourceGradient : SpatialIndex → L2D (ball base outerRadius)),
      (∀ index, HasWeakDerivOn (ball base outerRadius) index reflectedFunction (gradient index)) →
      (∀ index, HasWeakDerivOn (ball base outerRadius) index source (sourceGradient index)) →
      LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
        source reflectedFunction (fun index => gradient index) →
      ((reflectedFunction : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 base h3Radius)]
        function) →
      (∀ index, (gradient index : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 base h3Radius)]
        fun point => fderivWithin ℝ function (closedBall base h3Radius ∩ range (𝓡∂ 3))
          point (spatialDirection index)) →
      ∀ bound : ℝ, 0 ≤ bound →
      ‖source‖ + ‖reflectedFunction‖ ≤ bound →
      (∀ index, ‖gradient index‖ ≤ bound) →
      (∀ index, ‖sourceGradient index‖ ≤ bound) →
      (∀ point ∈ closedBall base radius ∩ range (𝓡∂ 3),
        ‖scalarFirstJetWithin (closedBall base radius ∩ range (𝓡∂ 3)) function point‖ ≤ constant * bound) ∧
      ∀ first ∈ closedBall base radius ∩ range (𝓡∂ 3),
        ∀ last ∈ closedBall base radius ∩ range (𝓡∂ 3),
          dist (fderivWithin ℝ function (closedBall base radius ∩ range (𝓡∂ 3)) first)
              (fderivWithin ℝ function (closedBall base radius ∩ range (𝓡∂ 3)) last) ≤
            constant * bound * dist first last ^ (1 / 2 : ℝ) := by
  have hh3Radius : 0 < h3Radius := hradius.trans hfirst
  obtain ⟨regularityConstant, hregularityNonnegative, hregularity⟩ :=
    exists_uniform_boundary_third_derivatives operator hoperator htransport hzeroth
      base hbase hh3Radius.le hsecond hthird coefficients
  obtain ⟨embeddingConstant, hembeddingNonnegative, hembedding⟩ :=
    exists_uniform_halfBall_firstJet_bound_of_third_weak_derivatives base hbase hradius hfirst
  refine ⟨embeddingConstant * (1 + regularityConstant), by positivity, ?_⟩
  intro function hsmooth reflectedFunction source gradient sourceGradient hgradient hsourceGradient
    hsolution hfunctionEq hgradientEq bound hbound hvalueBound hgradientBound hsourceGradientBound
  let upper := openUpperHalfBall (0 : SpatialIndex) base h3Radius
  let domain := closedBall base h3Radius ∩ range (𝓡∂ 3)
  let derivative := fun index point => fderivWithin ℝ function domain point (spatialDirection index)
  have hupperOpen : IsOpen upper := isOpen_openUpperHalfBall 0 base h3Radius
  have hupperOuter : upper ⊆ ball base outerRadius :=
    inter_subset_left.trans (ball_subset_ball (hsecond.trans hthird).le)
  let restrictUpper (value : L2D (ball base outerRadius)) : L2D upper :=
    restrictL2 (Ω := upper) (extendL2 isOpen_ball.measurableSet value)
  have hrestrictEq (value : L2D (ball base outerRadius)) :
      (restrictUpper value : SpatialPoint → ℝ) =ᵐ[volume.restrict upper] value :=
    coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet hupperOpen.measurableSet hupperOuter value
  have hrestrictNorm (value : L2D (ball base outerRadius)) : ‖restrictUpper value‖ ≤ ‖value‖ :=
    norm_restrictL2_extendL2_le isOpen_ball.measurableSet value
  have hfunctionRep : (restrictUpper reflectedFunction : SpatialPoint → ℝ) =ᵐ[volume.restrict upper] function :=
    (hrestrictEq reflectedFunction).trans hfunctionEq
  have hderivativeRep (index : SpatialIndex) :
      (restrictUpper (gradient index) : SpatialPoint → ℝ) =ᵐ[volume.restrict upper] derivative index :=
    (hrestrictEq (gradient index)).trans (hgradientEq index)
  obtain ⟨hessian, third, hhessianWeak, hthirdWeak, hhessianBound, hthirdBound⟩ :=
    hregularity reflectedFunction source gradient sourceGradient bound hbound hgradient hsourceGradient
      hsolution hvalueBound hgradientBound hsourceGradientBound
  have hweakFirst (index : SpatialIndex) : HasWeakGradOn upper (derivative index)
      (fun direction => (hessian direction index : SpatialPoint → ℝ)) := by
    have hweakClass : HasWeakGradOn upper (restrictUpper (gradient index))
        (fun direction => (hessian direction index : SpatialPoint → ℝ)) := by
      intro test htest hsupport hsubset direction
      exact hhessianWeak direction index test htest hsupport hsubset
    exact hweakClass.congr_ae (hderivativeRep index) (fun _ => EventuallyEq.rfl)
  have hmem : MemLp function 2 (volume.restrict upper) :=
    (Lp.memLp (restrictUpper reflectedFunction)).ae_eq hfunctionRep
  have hfirstMem (index : SpatialIndex) : MemLp (derivative index) 2 (volume.restrict upper) :=
    (Lp.memLp (restrictUpper (gradient index))).ae_eq (hderivativeRep index)
  let commonBound : ℝ≥0 := ⟨(1 + regularityConstant) * bound, by positivity⟩
  have hboundCommon : bound ≤ (commonBound : ℝ) := by
    change bound ≤ (1 + regularityConstant) * bound
    nlinarith [mul_nonneg hregularityNonnegative hbound]
  have hregularityCommon : regularityConstant * bound ≤ (commonBound : ℝ) := by
    change regularityConstant * bound ≤ (1 + regularityConstant) * bound
    nlinarith
  have hvalueNorm : ‖restrictUpper reflectedFunction‖ ≤ (commonBound : ℝ) :=
    (hrestrictNorm reflectedFunction).trans
      (((le_add_of_nonneg_left (norm_nonneg source)).trans hvalueBound).trans hboundCommon)
  have hfirstNorm (index : SpatialIndex) : ‖restrictUpper (gradient index)‖ ≤ (commonBound : ℝ) :=
    (hrestrictNorm (gradient index)).trans ((hgradientBound index).trans hboundCommon)
  have hvalueELp : eLpNorm function 2 (volume.restrict upper) ≤ (commonBound : ℝ≥0∞) := by
    rw [← eLpNorm_congr_ae hfunctionRep]
    exact eLpNorm_le_nnreal_of_L2_norm_bound hvalueNorm
  have hfirstELp (index : SpatialIndex) : eLpNorm (derivative index) 2 (volume.restrict upper) ≤
      (commonBound : ℝ≥0∞) := by
    rw [← eLpNorm_congr_ae (hderivativeRep index)]
    exact eLpNorm_le_nnreal_of_L2_norm_bound (hfirstNorm index)
  have hhessianELp (first second : SpatialIndex) :
      eLpNorm (hessian first second : SpatialPoint → ℝ) 2 (volume.restrict upper) ≤
        (commonBound : ℝ≥0∞) :=
    eLpNorm_le_nnreal_of_L2_norm_bound ((hhessianBound first second).trans hregularityCommon)
  have hthirdELp (first second direction : SpatialIndex) :
      eLpNorm (third first second direction : SpatialPoint → ℝ) 2 (volume.restrict upper) ≤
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
    change ‖scalarFirstJetWithin (closedBall base radius ∩ range (𝓡∂ 3)) function point‖ ≤
      embeddingConstant * ((1 + regularityConstant) * bound) at h
    simpa only [mul_assoc] using h
  · intro first hfirstPoint last hlastPoint
    have h := hfirstJet.2 first hfirstPoint last hlastPoint
    change dist (fderivWithin ℝ function (closedBall base radius ∩ range (𝓡∂ 3)) first)
        (fderivWithin ℝ function (closedBall base radius ∩ range (𝓡∂ 3)) last) ≤
      embeddingConstant * ((1 + regularityConstant) * bound) * dist first last ^ (1 / 2 : ℝ) at h
    simpa only [mul_assoc] using h

end

end JSPPenrose
