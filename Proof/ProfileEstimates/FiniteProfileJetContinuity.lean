module

public import ProfileEstimates.FiniteProfileJet

/-! Continuous dependence of the finite second-map formulas on their actual jet entries. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.FixedProfileJet

noncomputable section

open CoupledWarp Matrix
open scoped BigOperators Topology

variable {X : Type*} [TopologicalSpace X]

theorem continuous_scalar_fields (inverseMetric : X → CovariantTensor) (jet : X → Input)
    (scale : ℝ) (hscale : 0 < scale) (hinverse : Continuous inverseMetric) (hjet : Continuous jet) :
    Continuous (fun x => height (inverseMetric x) scale hscale (jet x)) ∧
    Continuous (fun x => denominator (inverseMetric x) scale hscale (jet x)) ∧
    Continuous (fun x => fluxWeight (inverseMetric x) scale hscale (jet x)) ∧
    Continuous (fun x => conformalWeight (inverseMetric x) scale hscale (jet x)) ∧
    Continuous (fun x => response (inverseMetric x) scale hscale (jet x)) ∧
    Continuous (fun x => correction (inverseMetric x) scale hscale (jet x)) := by
  have hgradient : Continuous (fun x => gradient (inverseMetric x) (jet x)) :=
    hinverse.matrix_mulVec hjet.snd.snd.fst
  have hnorm : Continuous (fun x => slopeNormSq (inverseMetric x) (jet x)) :=
    continuous_const.max (hjet.snd.snd.fst.dotProduct hgradient)
  have hheight : Continuous (fun x => height (inverseMetric x) scale hscale (jet x)) :=
    (profileHeight_contDiff (V := ℝ) scale hscale).continuous.comp
      (hjet.fst.prodMk hnorm.sqrt)
  have hlapse := (profileLapse_contDiff scale).continuous.comp hheight
  have hslope := (profileSlope_contDiff scale).continuous.comp hheight
  have hdenominator : Continuous (fun x => denominator (inverseMetric x) scale hscale (jet x)) :=
    continuous_const.add ((hlapse.pow 2).mul hnorm)
  have hroot := hdenominator.sqrt
  have hflux : Continuous (fun x => fluxWeight (inverseMetric x) scale hscale (jet x)) :=
    hlapse.div hroot (fun x => (Real.sqrt_pos.mpr (denominator_pos _ _ _ _)).ne')
  have hweight : Continuous (fun x => conformalWeight (inverseMetric x) scale hscale (jet x)) :=
    ((Real.continuous_exp.comp (continuous_const.mul hheight)).mul hlapse).mul hroot
  have hresponse : Continuous (fun x => response (inverseMetric x) scale hscale (jet x)) := by
    simp only [response, normSquareResponse, logarithmicSlope_profileLapse]
    change Continuous (fun x => 4 + profileSlope scale (height (inverseMetric x) scale hscale (jet x)) *
      (1 - (denominator (inverseMetric x) scale hscale (jet x))⁻¹))
    exact continuous_const.add (hslope.mul
      (continuous_const.sub (hdenominator.inv₀ (fun x => (denominator_pos _ _ _ _).ne'))))
  exact ⟨hheight, hdenominator, hflux, hweight, hresponse,
    ((hslope.add continuous_const).div hresponse (fun x => (response_pos _ _ _ _).ne')).mul
      (hflux.pow 2)⟩

theorem continuous_vector_tensor_fields (metric inverseMetric tensor : X → CovariantTensor)
    (jet : X → Input) (scale : ℝ) (hscale : 0 < scale) (homotopy : X → ℝ)
    (hmetric : Continuous metric) (hinverse : Continuous inverseMetric) (htensor : Continuous tensor)
    (hjet : Continuous jet) (hhomotopy : Continuous homotopy) :
    Continuous (fun x => heightCovector (inverseMetric x) scale hscale (jet x)) ∧
    Continuous (fun x => slopeVector (inverseMetric x) scale hscale (jet x)) ∧
    Continuous (fun x => sumTensor (inverseMetric x) (tensor x) scale hscale (jet x)) ∧
    Continuous (fun x => differenceTensor (inverseMetric x) (tensor x) scale hscale (jet x)) ∧
    Continuous (fun x => tensorDrift (inverseMetric x) (tensor x) scale hscale (jet x)) ∧
    Continuous (fun x => vectorLoad (inverseMetric x) (tensor x) scale hscale (homotopy x) (jet x)) ∧
    Continuous (fun x => weightedTensor (metric x) (inverseMetric x) scale hscale (jet x)) := by
  obtain ⟨hheight, hD, hflux, hweight, hresponse, hcorrection⟩ :=
    continuous_scalar_fields inverseMetric jet scale hscale hinverse hjet
  have hgradient : Continuous (fun x => gradient (inverseMetric x) (jet x)) :=
    hinverse.matrix_mulVec hjet.snd.snd.fst
  have hcovector : Continuous (fun x => heightCovector (inverseMetric x) scale hscale (jet x)) :=
    (hresponse.inv₀ (fun x => (response_pos _ _ _ _).ne')).smul
      (((continuous_const (y := (4 : ℝ))).smul hjet.snd.fst).sub
        ((hflux.pow 2).smul (hjet.snd.snd.snd.matrix_mulVec hgradient)))
  have hslope : Continuous (fun x => slopeVector (inverseMetric x) scale hscale (jet x)) :=
    hflux.smul hgradient
  have hsum : Continuous (fun x => sumTensor (inverseMetric x) (tensor x) scale hscale (jet x)) :=
    htensor.add (hflux.smul hjet.snd.snd.snd)
  have hfluxCovector := hflux.smul hjet.snd.snd.fst
  have hdifference : Continuous (fun x => differenceTensor (inverseMetric x) (tensor x) scale hscale (jet x)) :=
    hsum.add (((profileSlope_contDiff scale).continuous.comp hheight).smul
      ((hcovector.matrix_vecMulVec hfluxCovector).add (hfluxCovector.matrix_vecMulVec hcovector)))
  have htensorPairing : Continuous (fun x => tensorPairing (tensor x)
      (slopeVector (inverseMetric x) scale hscale (jet x)) (gradient (inverseMetric x) (jet x))) := by
    unfold tensorPairing
    apply continuous_finsetSum Finset.univ
    intro row _
    apply continuous_finsetSum Finset.univ
    intro column _
    exact ((htensor.matrix_elem row column).mul ((continuous_apply row).comp hslope)).mul
      ((continuous_apply column).comp hgradient)
  have hdrift : Continuous (fun x => tensorDrift (inverseMetric x) (tensor x) scale hscale (jet x)) :=
    (hinverse.matrix_mulVec (htensor.matrix_transpose.matrix_mulVec hslope)).sub
      ((hcorrection.mul htensorPairing).smul hgradient)
  exact ⟨hcovector, hslope, hsum, hdifference, hdrift,
    (((continuous_const.sub hhomotopy).max continuous_const).mul hweight).smul hdrift,
    (continuous_const.mul hweight).smul
      (hmetric.sub (hcorrection.smul (hjet.snd.snd.fst.matrix_vecMulVec hjet.snd.snd.fst)))⟩

private theorem continuous_tensorPairing (tensor : X → CovariantTensor) (first second : X → CartesianPoint)
    (htensor : Continuous tensor) (hfirst : Continuous first) (hsecond : Continuous second) :
    Continuous (fun x => tensorPairing (tensor x) (first x) (second x)) := by
  unfold tensorPairing
  apply continuous_finsetSum Finset.univ
  intro row _
  apply continuous_finsetSum Finset.univ
  intro column _
  exact ((htensor.matrix_elem row column).mul ((continuous_apply row).comp hfirst)).mul
    ((continuous_apply column).comp hsecond)

private theorem continuous_tensor_contractions (inverseMetric tensor : X → CovariantTensor)
    (hinverse : Continuous inverseMetric) (htensor : Continuous tensor) :
    Continuous (fun x => tensorTrace (inverseMetric x) (tensor x)) ∧
      Continuous (fun x => tensorNormSq (inverseMetric x) (tensor x)) := by
  constructor
  · unfold tensorTrace
    apply continuous_finsetSum Finset.univ
    intro first _
    apply continuous_finsetSum Finset.univ
    intro second _
    exact (hinverse.matrix_elem first second).mul (htensor.matrix_elem first second)
  · unfold tensorNormSq
    apply continuous_finsetSum Finset.univ
    intro first _
    apply continuous_finsetSum Finset.univ
    intro second _
    apply continuous_finsetSum Finset.univ
    intro third _
    apply continuous_finsetSum Finset.univ
    intro fourth _
    exact (((hinverse.matrix_elem first third).mul (hinverse.matrix_elem second fourth)).mul
      (htensor.matrix_elem first second)).mul (htensor.matrix_elem third fourth)

theorem continuous_loads (inverseMetric tensor : X → CovariantTensor) (jet : X → Input)
    (scale : ℝ) (hscale : 0 < scale) (homotopy : X → ℝ)
    (delta capillarity epsilon penaltySize : ℝ)
    (sourceWeight penaltyZero penaltyOne : X → ℝ) (penalty : ℝ → ℝ)
    (normal : X → CartesianPoint) (meanCurvature tangentialTrace boundaryWeight : X → ℝ)
    (switch : ℝ → ℝ) (hinverse : Continuous inverseMetric) (htensor : Continuous tensor)
    (hjet : Continuous jet) (hhomotopy : Continuous homotopy)
    (hsourceWeight : Continuous sourceWeight) (hpenaltyZero : Continuous penaltyZero)
    (hpenaltyOne : Continuous penaltyOne) (hpenalty : Continuous penalty)
    (hnormal : Continuous normal) (hmean : Continuous meanCurvature)
    (htangent : Continuous tangentialTrace) (hboundary : Continuous boundaryWeight)
    (hswitch : Continuous switch) :
    Continuous (fun x => scalarLoad (inverseMetric x) (tensor x) scale hscale (homotopy x)
      delta capillarity epsilon penaltySize (sourceWeight x) (penaltyZero x) (penaltyOne x) penalty (jet x)) ∧
    Continuous (fun x => boundaryLoad (inverseMetric x) (tensor x) scale hscale (homotopy x)
      (normal x) (meanCurvature x) (tangentialTrace x) (boundaryWeight x) switch (jet x)) := by
  obtain ⟨hheight, hD, hflux, hweight, hresponse, hcorrection⟩ :=
    continuous_scalar_fields inverseMetric jet scale hscale hinverse hjet
  obtain ⟨hcovector, hslope, hsum, hdifference, hdrift, _, _⟩ :=
    continuous_vector_tensor_fields (fun _ => 0) inverseMetric tensor jet scale hscale homotopy
      continuous_const hinverse htensor hjet hhomotopy
  have hgradient : Continuous (fun x => gradient (inverseMetric x) (jet x)) :=
    hinverse.matrix_mulVec hjet.snd.snd.fst
  have hnorm : Continuous (fun x => slopeNormSq (inverseMetric x) (jet x)) :=
    continuous_const.max (hjet.snd.snd.fst.dotProduct hgradient)
  have htraceSum := (continuous_tensor_contractions inverseMetric _ hinverse hsum).1
  have htraceDifference := continuous_tensor_contractions inverseMetric _ hinverse hdifference
  have htrace : Continuous (fun x => traceValue (inverseMetric x) (tensor x) scale hscale (jet x)) :=
    htraceSum.sub (hcorrection.mul (continuous_tensorPairing _ _ _ hsum hgradient hgradient))
  have hheightGradient := hinverse.matrix_mulVec hcovector
  have hheightPair := (hflux.smul hjet.snd.snd.fst).dotProduct hheightGradient
  have hslopeProfile := (profileSlope_contDiff scale).continuous.comp hheight
  have hquadraticLeading : Continuous (fun x =>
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
            (inverseMetric x *ᵥ heightCovector (inverseMetric x) scale hscale (jet x))) ^ 2)) :=
    (((htraceDifference.2.sub (htraceDifference.1.pow 2)).div_const 2).add
      (continuous_const.mul ((continuous_tensorPairing _ _ _ hdifference hslope hheightGradient).sub
        (htraceDifference.1.mul hheightPair)))).add
      ((continuous_const.mul (hslopeProfile.add continuous_const)).mul
        ((hcovector.dotProduct hheightGradient).sub (hheightPair.pow 2)))
  have hquadratic : Continuous (fun x => quadratic (inverseMetric x) (tensor x) scale hscale (jet x)) :=
    hquadraticLeading.add
      (htrace.mul ((htrace.add (((hslopeProfile.add continuous_const).div hresponse
        (fun x => (response_pos _ _ _ _).ne')).mul
          (continuous_tensorPairing _ _ _ hsum hslope hslope))).add
            ((continuous_const.mul (hslopeProfile.add continuous_const)).mul hheightPair)))
  have hnormalPair := (hflux.smul hjet.snd.snd.fst).dotProduct hnormal
  have hnormalDrift := (continuous_tensorPairing _ _ _ htensor hslope hnormal).sub
    ((hcorrection.mul (continuous_tensorPairing _ _ _ htensor hslope hgradient)).mul
      (hjet.snd.snd.fst.dotProduct hnormal))
  constructor
  · exact ((continuous_const.min (continuous_const.sub hhomotopy)).mul hweight).mul
      ((((continuous_const.mul hquadratic).add hsourceWeight).add
        ((((continuous_const.mul continuous_const).mul
          ((profileLapse_contDiff scale).continuous.comp hheight)).mul hnorm).div hD.sqrt
            (fun x => (Real.sqrt_pos.mpr (denominator_pos _ _ _ _)).ne'))).sub
        (((hpenalty.comp (continuous_const.mul (hheight.add continuous_const))).mul continuous_const).mul
          (hpenaltyZero.add ((continuous_const.sub (hD.inv₀
            (fun x => (denominator_pos _ _ _ _).ne'))).mul hpenaltyOne))))
  · exact (((continuous_const.min (continuous_const.sub hhomotopy)).mul hweight).mul
      (continuous_const.sub ((continuous_const.sub
        ((continuous_const.sub hhomotopy).max continuous_const)).mul (hswitch.comp hheight)))).mul
          (((hmean.neg.add (hnormalPair.mul (htrace.sub htangent))).sub
            (hboundary.mul (hD.inv₀ (fun x => (denominator_pos _ _ _ _).ne')))).sub
              ((continuous_const.sub ((continuous_const.sub hhomotopy).max continuous_const)).mul hnormalDrift))

end

end JSPPenrose.FixedProfileJet
