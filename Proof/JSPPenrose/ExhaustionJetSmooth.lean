import JSPPenrose.ExhaustionBulkIntegral

/-! Smooth finite-state formulas for the second equation, including zero first covectors. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace JSPPenrose.FixedProfileJet

noncomputable section

open CoupledWarp Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {point : X}

private theorem smooth_dot {first second : X → CartesianPoint}
    (hfirst : ContDiffAt ℝ ∞ first point) (hsecond : ContDiffAt ℝ ∞ second point) :
    ContDiffAt ℝ ∞ (fun x => first x ⬝ᵥ second x) point := by
  unfold dotProduct
  exact ContDiffAt.sum fun index _ => ((contDiffAt_pi.mp hfirst) index).mul
    ((contDiffAt_pi.mp hsecond) index)

private theorem smooth_mulVec {tensor : X → CovariantTensor} {vector : X → CartesianPoint}
    (htensor : ContDiffAt ℝ ∞ tensor point) (hvector : ContDiffAt ℝ ∞ vector point) :
    ContDiffAt ℝ ∞ (fun x => tensor x *ᵥ vector x) point := by
  apply contDiffAt_pi.mpr
  intro row
  exact smooth_dot ((contDiffAt_pi.mp htensor) row) hvector

private theorem smooth_vecMulVec {first second : X → CartesianPoint}
    (hfirst : ContDiffAt ℝ ∞ first point) (hsecond : ContDiffAt ℝ ∞ second point) :
    ContDiffAt ℝ ∞ (fun x => vecMulVec (first x) (second x)) point := by
  apply contDiffAt_pi.mpr
  intro row
  apply contDiffAt_pi.mpr
  intro column
  exact ((contDiffAt_pi.mp hfirst) row).mul ((contDiffAt_pi.mp hsecond) column)

private theorem smooth_pairing {tensor : X → CovariantTensor} {first second : X → CartesianPoint}
    (htensor : ContDiffAt ℝ ∞ tensor point)
    (hfirst : ContDiffAt ℝ ∞ first point) (hsecond : ContDiffAt ℝ ∞ second point) :
    ContDiffAt ℝ ∞ (fun x => tensorPairing (tensor x) (first x) (second x)) point := by
  unfold tensorPairing
  apply ContDiffAt.sum
  intro row _
  apply ContDiffAt.sum
  intro column _
  exact ((((contDiffAt_pi.mp ((contDiffAt_pi.mp htensor) row)) column).mul
    ((contDiffAt_pi.mp hfirst) row)).mul ((contDiffAt_pi.mp hsecond) column))

private theorem smooth_contractions {inverseMetric tensor : X → CovariantTensor}
    (hinverse : ContDiffAt ℝ ∞ inverseMetric point) (htensor : ContDiffAt ℝ ∞ tensor point) :
    ContDiffAt ℝ ∞ (fun x => tensorTrace (inverseMetric x) (tensor x)) point ∧
      ContDiffAt ℝ ∞ (fun x => tensorNormSq (inverseMetric x) (tensor x)) point := by
  have hinverseEntry row column := (contDiffAt_pi.mp ((contDiffAt_pi.mp hinverse) row)) column
  have htensorEntry row column := (contDiffAt_pi.mp ((contDiffAt_pi.mp htensor) row)) column
  constructor
  · unfold tensorTrace
    exact ContDiffAt.sum fun row _ => ContDiffAt.sum fun column _ =>
      (hinverseEntry row column).mul (htensorEntry row column)
  · unfold tensorNormSq
    exact ContDiffAt.sum fun row _ => ContDiffAt.sum fun column _ =>
      ContDiffAt.sum fun first _ => ContDiffAt.sum fun second _ =>
        (((hinverseEntry row first).mul (hinverseEntry column second)).mul
          (htensorEntry row column)).mul (htensorEntry first second)

theorem scalar_fields_contDiffAt (inverseMetric : X → CovariantTensor) (jet : X → Input)
    (scale : ℝ) (hscale : 0 < scale)
    (hinverse : ContDiffAt ℝ ∞ inverseMetric point) (hjet : ContDiffAt ℝ ∞ jet point)
    (hnonnegative : ∀ᶠ x in 𝓝 point,
      0 ≤ (jet x).2.2.1 ⬝ᵥ (inverseMetric x *ᵥ (jet x).2.2.1)) :
    ContDiffAt ℝ ∞ (fun x => height (inverseMetric x) scale hscale (jet x)) point ∧
    ContDiffAt ℝ ∞ (fun x => denominator (inverseMetric x) scale hscale (jet x)) point ∧
    ContDiffAt ℝ ∞ (fun x => fluxWeight (inverseMetric x) scale hscale (jet x)) point ∧
    ContDiffAt ℝ ∞ (fun x => conformalWeight (inverseMetric x) scale hscale (jet x)) point ∧
    ContDiffAt ℝ ∞ (fun x => response (inverseMetric x) scale hscale (jet x)) point ∧
    ContDiffAt ℝ ∞ (fun x => correction (inverseMetric x) scale hscale (jet x)) point := by
  have hgradient : ContDiffAt ℝ ∞ (fun x => gradient (inverseMetric x) (jet x)) point :=
    smooth_mulVec hinverse hjet.snd.snd.fst
  have hnorm : ContDiffAt ℝ ∞ (fun x => slopeNormSq (inverseMetric x) (jet x)) point := by
    apply (smooth_dot hjet.snd.snd.fst hgradient).congr_of_eventuallyEq
    filter_upwards [hnonnegative] with x hx
    exact max_eq_right hx
  have hequation : ∀ᶠ x in 𝓝 point,
      heightResidual (profileLapse scale) (slopeNormSq (inverseMetric x) (jet x))
        (height (inverseMetric x) scale hscale (jet x)) = (jet x).1 := by
    exact Eventually.of_forall fun x => by
      have h := CoupledWarp.profileHeight_equation (V := ℝ) scale hscale
        ((jet x).1, Real.sqrt (slopeNormSq (inverseMetric x) (jet x)))
      simpa only [height, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (show 0 ≤ slopeNormSq (inverseMetric x) (jet x) from le_max_left _ _)] using! h
  have hheight := contDiffAt_height_of_normSquare_equation (profileLapse scale)
    (profileLapse_contDiff scale) (profileLapse_pos scale) (profileLapse_monotone hscale.le)
    (fun x => height (inverseMetric x) scale hscale (jet x)) (fun x => (jet x).1)
    (fun x => slopeNormSq (inverseMetric x) (jet x)) hjet.fst hnorm
    (Eventually.of_forall fun _ => le_max_left _ _) hequation
  have hlapse := (profileLapse_contDiff scale).contDiffAt.comp point hheight
  have hslope := (profileSlope_contDiff scale).contDiffAt.comp point hheight
  have hdenominator : ContDiffAt ℝ ∞ (fun x => denominator (inverseMetric x) scale hscale (jet x)) point :=
    contDiffAt_const.add ((hlapse.pow 2).mul hnorm)
  have hroot := hdenominator.sqrt (denominator_pos _ _ _ _).ne'
  have hflux : ContDiffAt ℝ ∞ (fun x => fluxWeight (inverseMetric x) scale hscale (jet x)) point :=
    hlapse.div hroot (Real.sqrt_pos.mpr (denominator_pos _ _ _ _)).ne'
  have hweight : ContDiffAt ℝ ∞ (fun x => conformalWeight (inverseMetric x) scale hscale (jet x)) point :=
    ((contDiffAt_const.mul hheight).exp.mul hlapse).mul hroot
  have hresponse : ContDiffAt ℝ ∞ (fun x => response (inverseMetric x) scale hscale (jet x)) point := by
    simpa only [response, normSquareResponse, logarithmicSlope_profileLapse] using!
      contDiffAt_const.add (hslope.mul (contDiffAt_const.sub
        (hdenominator.inv (denominator_pos _ _ _ _).ne')))
  exact ⟨hheight, hdenominator, hflux, hweight, hresponse,
    ((hslope.add contDiffAt_const).div hresponse (response_pos _ _ _ _).ne').mul (hflux.pow 2)⟩

theorem vector_tensor_fields_contDiffAt
    (metric inverseMetric tensor : X → CovariantTensor) (jet : X → Input)
    (scale : ℝ) (hscale : 0 < scale) (homotopy : ℝ)
    (hmetric : ContDiffAt ℝ ∞ metric point) (hinverse : ContDiffAt ℝ ∞ inverseMetric point)
    (htensor : ContDiffAt ℝ ∞ tensor point) (hjet : ContDiffAt ℝ ∞ jet point)
    (hnonnegative : ∀ᶠ x in 𝓝 point,
      0 ≤ (jet x).2.2.1 ⬝ᵥ (inverseMetric x *ᵥ (jet x).2.2.1)) :
    ContDiffAt ℝ ∞ (fun x => heightCovector (inverseMetric x) scale hscale (jet x)) point ∧
    ContDiffAt ℝ ∞ (fun x => slopeVector (inverseMetric x) scale hscale (jet x)) point ∧
    ContDiffAt ℝ ∞ (fun x => sumTensor (inverseMetric x) (tensor x) scale hscale (jet x)) point ∧
    ContDiffAt ℝ ∞ (fun x => differenceTensor (inverseMetric x) (tensor x) scale hscale (jet x)) point ∧
    ContDiffAt ℝ ∞ (fun x => tensorDrift (inverseMetric x) (tensor x) scale hscale (jet x)) point ∧
    ContDiffAt ℝ ∞ (fun x => vectorLoad (inverseMetric x) (tensor x) scale hscale homotopy (jet x)) point ∧
    ContDiffAt ℝ ∞ (fun x => weightedTensor (metric x) (inverseMetric x) scale hscale (jet x)) point := by
  obtain ⟨hheight, hdenominator, hflux, hweight, hresponse, hcorrection⟩ :=
    scalar_fields_contDiffAt inverseMetric jet scale hscale hinverse hjet hnonnegative
  have hgradient : ContDiffAt ℝ ∞ (fun x => gradient (inverseMetric x) (jet x)) point :=
    smooth_mulVec hinverse hjet.snd.snd.fst
  have hcovector : ContDiffAt ℝ ∞ (fun x => heightCovector (inverseMetric x) scale hscale (jet x)) point :=
    (hresponse.inv (response_pos _ _ _ _).ne').smul
      (((contDiffAt_const (c := (4:ℝ))).smul hjet.snd.fst).sub
        ((hflux.pow 2).smul (smooth_mulVec hjet.snd.snd.snd hgradient)))
  have hslope : ContDiffAt ℝ ∞ (fun x => slopeVector (inverseMetric x) scale hscale (jet x)) point :=
    hflux.smul hgradient
  have hsum : ContDiffAt ℝ ∞ (fun x => sumTensor (inverseMetric x) (tensor x) scale hscale (jet x)) point :=
    htensor.add (hflux.smul hjet.snd.snd.snd)
  have hfluxCovector := hflux.smul hjet.snd.snd.fst
  have hdifference : ContDiffAt ℝ ∞
      (fun x => differenceTensor (inverseMetric x) (tensor x) scale hscale (jet x)) point :=
    hsum.add (((profileSlope_contDiff scale).contDiffAt.comp point hheight).smul
      ((smooth_vecMulVec hcovector hfluxCovector).add (smooth_vecMulVec hfluxCovector hcovector)))
  have htranspose : ContDiffAt ℝ ∞ (fun x => (tensor x).transpose) point := by
    exact contDiffAt_pi.mpr fun row => contDiffAt_pi.mpr fun column =>
      (contDiffAt_pi.mp ((contDiffAt_pi.mp htensor) column)) row
  have hdrift : ContDiffAt ℝ ∞ (fun x => tensorDrift (inverseMetric x) (tensor x) scale hscale (jet x)) point :=
    (smooth_mulVec hinverse (smooth_mulVec htranspose hslope)).sub
      ((hcorrection.mul (smooth_pairing htensor hslope hgradient)).smul hgradient)
  exact ⟨hcovector, hslope, hsum, hdifference, hdrift,
    (contDiffAt_const.mul hweight).smul hdrift,
    (contDiffAt_const.mul hweight).smul
      (hmetric.sub (hcorrection.smul (smooth_vecMulVec hjet.snd.snd.fst hjet.snd.snd.fst)))⟩

theorem density_fields_contDiffAt
    (density : X → ℝ) (metric inverseMetric tensor : X → CovariantTensor) (jet : X → Input)
    (scale : ℝ) (hscale : 0 < scale)
    (homotopy delta capillarity epsilon penaltySize : ℝ)
    (sourceWeight penaltyZero penaltyOne : X → ℝ) (penalty : ℝ → ℝ)
    (hdensity : ContDiffAt ℝ ∞ density point) (hmetric : ContDiffAt ℝ ∞ metric point)
    (hinverse : ContDiffAt ℝ ∞ inverseMetric point) (htensor : ContDiffAt ℝ ∞ tensor point)
    (hjet : ContDiffAt ℝ ∞ jet point)
    (hnonnegative : ∀ᶠ x in 𝓝 point,
      0 ≤ (jet x).2.2.1 ⬝ᵥ (inverseMetric x *ᵥ (jet x).2.2.1))
    (hsourceWeight : ContDiffAt ℝ ∞ sourceWeight point)
    (hpenaltyZero : ContDiffAt ℝ ∞ penaltyZero point)
    (hpenaltyOne : ContDiffAt ℝ ∞ penaltyOne point) (hpenalty : ContDiff ℝ ∞ penalty) :
    ContDiffAt ℝ ∞ (fun x => densityPrincipal (density x) (metric x) (inverseMetric x)
      scale hscale (jet x)) point ∧
    ContDiffAt ℝ ∞ (fun x => densityDrift (density x) (inverseMetric x) (tensor x)
      scale hscale homotopy (jet x)) point ∧
    ContDiffAt ℝ ∞ (fun x => density x * scalarLoad (inverseMetric x) (tensor x)
      scale hscale homotopy delta capillarity epsilon penaltySize
      (sourceWeight x) (penaltyZero x) (penaltyOne x) penalty (jet x)) point := by
  obtain ⟨hheight, hdenominator, hflux, hweight, hresponse, hcorrection⟩ :=
    scalar_fields_contDiffAt inverseMetric jet scale hscale hinverse hjet hnonnegative
  obtain ⟨hcovector, hslope, hsum, hdifference, hdrift, hvector, hweighted⟩ :=
    vector_tensor_fields_contDiffAt metric inverseMetric tensor jet scale hscale homotopy
      hmetric hinverse htensor hjet hnonnegative
  have hgradient : ContDiffAt ℝ ∞ (fun x => gradient (inverseMetric x) (jet x)) point :=
    smooth_mulVec hinverse hjet.snd.snd.fst
  have htraceSum := (smooth_contractions hinverse hsum).1
  have htraceDifference := smooth_contractions hinverse hdifference
  have htrace : ContDiffAt ℝ ∞ (fun x => traceValue (inverseMetric x) (tensor x) scale hscale (jet x)) point :=
    htraceSum.sub (hcorrection.mul (smooth_pairing hsum hgradient hgradient))
  have hheightGradient := smooth_mulVec hinverse hcovector
  have hheightPair := smooth_dot (hflux.smul hjet.snd.snd.fst) hheightGradient
  have hslopeProfile := (profileSlope_contDiff scale).contDiffAt.comp point hheight
  have hleading : ContDiffAt ℝ ∞ (fun x =>
      (tensorNormSq (inverseMetric x) (differenceTensor (inverseMetric x) (tensor x) scale hscale (jet x)) -
        tensorTrace (inverseMetric x) (differenceTensor (inverseMetric x) (tensor x) scale hscale (jet x)) ^ 2) / 2 +
      2 * (tensorPairing (differenceTensor (inverseMetric x) (tensor x) scale hscale (jet x))
          (slopeVector (inverseMetric x) scale hscale (jet x))
          (inverseMetric x *ᵥ heightCovector (inverseMetric x) scale hscale (jet x)) -
        tensorTrace (inverseMetric x) (differenceTensor (inverseMetric x) (tensor x) scale hscale (jet x)) *
          ((fluxWeight (inverseMetric x) scale hscale (jet x) • (jet x).2.2.1) ⬝ᵥ
            (inverseMetric x *ᵥ heightCovector (inverseMetric x) scale hscale (jet x)))) +
      4 * (profileSlope scale (height (inverseMetric x) scale hscale (jet x)) + 1) *
        ((heightCovector (inverseMetric x) scale hscale (jet x) ⬝ᵥ
            (inverseMetric x *ᵥ heightCovector (inverseMetric x) scale hscale (jet x))) -
          ((fluxWeight (inverseMetric x) scale hscale (jet x) • (jet x).2.2.1) ⬝ᵥ
            (inverseMetric x *ᵥ heightCovector (inverseMetric x) scale hscale (jet x))) ^ 2)) point :=
    (((htraceDifference.2.sub (htraceDifference.1.pow 2)).div_const 2).add
      (contDiffAt_const.mul ((smooth_pairing hdifference hslope hheightGradient).sub
        (htraceDifference.1.mul hheightPair)))).add
          ((contDiffAt_const.mul (hslopeProfile.add contDiffAt_const)).mul
            ((smooth_dot hcovector hheightGradient).sub (hheightPair.pow 2)))
  have hquadratic : ContDiffAt ℝ ∞ (fun x => quadratic (inverseMetric x) (tensor x) scale hscale (jet x)) point :=
    hleading.add (htrace.mul ((htrace.add (((hslopeProfile.add contDiffAt_const).div hresponse
      (response_pos _ _ _ _).ne').mul (smooth_pairing hsum hslope hslope))).add
        ((contDiffAt_const.mul (hslopeProfile.add contDiffAt_const)).mul hheightPair)))
  have hnorm : ContDiffAt ℝ ∞ (fun x => slopeNormSq (inverseMetric x) (jet x)) point := by
    apply (smooth_dot hjet.snd.snd.fst hgradient).congr_of_eventuallyEq
    filter_upwards [hnonnegative] with x hx
    exact max_eq_right hx
  have hlapse := (profileLapse_contDiff scale).contDiffAt.comp point hheight
  have hload : ContDiffAt ℝ ∞ (fun x => scalarLoad (inverseMetric x) (tensor x) scale hscale homotopy
      delta capillarity epsilon penaltySize (sourceWeight x) (penaltyZero x) (penaltyOne x) penalty (jet x)) point :=
    (contDiffAt_const.mul hweight).mul
      ((((contDiffAt_const.mul hquadratic).add hsourceWeight).add
        ((((contDiffAt_const.mul contDiffAt_const).mul hlapse).mul hnorm).div
          (hdenominator.sqrt (denominator_pos _ _ _ _).ne')
          (Real.sqrt_pos.mpr (denominator_pos _ _ _ _)).ne')).sub
        ((((hpenalty.contDiffAt.comp point (contDiffAt_const.mul (hheight.add contDiffAt_const))).mul
          contDiffAt_const).mul
            (hpenaltyZero.add ((contDiffAt_const.sub (hdenominator.inv
              (denominator_pos _ _ _ _).ne')).mul hpenaltyOne)))))
  refine ⟨?_, hdensity.smul hvector, hdensity.mul hload⟩
  apply contDiffAt_pi.mpr
  intro row
  apply contDiffAt_pi.mpr
  intro column
  apply hdensity.mul
  exact smooth_pairing hweighted
    (contDiffAt_pi.mpr fun index => (contDiffAt_pi.mp ((contDiffAt_pi.mp hinverse) index)) row)
    (contDiffAt_pi.mpr fun index => (contDiffAt_pi.mp ((contDiffAt_pi.mp hinverse) index)) column)

end

end JSPPenrose.FixedProfileJet
