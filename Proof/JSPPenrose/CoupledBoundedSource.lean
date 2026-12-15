module

public import JSPPenrose.CoupledTensorSource

/-!
The actual tensor trace and prescribed-value derivative give a bounded
continuous pointwise source for the frozen-value scalar equation.
-/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open scoped ContDiff RealInnerProductSpace

variable {X V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V]

def profileTensorSource (scale : ℝ) (hscale : 0 < scale)
    (prescribed : X → ℝ) (tensor : X → V →L[ℝ] V →L[ℝ] ℝ)
    (prescribedGradient : X → V) (point : X) (slope : V) : ℝ :=
  let height := profileHeight scale hscale (prescribed point, slope)
  coupledTensorTrace (profileLapse scale) height slope (tensor point) -
    fluxWeight (profileLapse scale) height slope *
      logarithmicSlope (profileLapse scale) height *
      axialCoefficient (profileLapse scale) height slope * inner ℝ (prescribedGradient point) slope

theorem profileTensorSource_continuous (scale : ℝ) (hscale : 0 < scale)
    (prescribed : X → ℝ) (hprescribed : Continuous prescribed)
    (tensor : X → V →L[ℝ] V →L[ℝ] ℝ) (htensor : Continuous tensor)
    (prescribedGradient : X → V) (hgradient : Continuous prescribedGradient) :
    Continuous (fun pair : X × V =>
      profileTensorSource scale hscale prescribed tensor prescribedGradient pair.1 pair.2) := by
  let height : X × V → ℝ := fun pair => profileHeight scale hscale (prescribed pair.1, pair.2)
  let slope : X × V → V := Prod.snd
  have hheight : Continuous height :=
    (profileHeight_contDiff scale hscale).continuous.comp
      ((hprescribed.comp continuous_fst).prodMk continuous_snd)
  have hlapse : Continuous (fun pair => profileLapse scale (height pair)) :=
    (profileLapse_contDiff scale).continuous.comp hheight
  have hlog : Continuous (fun pair => logarithmicSlope (profileLapse scale) (height pair)) := by
    simpa only [Function.comp_def,logarithmicSlope_profileLapse] using (profileSlope_contDiff scale).continuous.comp hheight
  have hdenominator : Continuous (fun pair => heightDenominator (profileLapse scale) (height pair) (slope pair)) := by
    exact continuous_const.add ((hlapse.pow 2).mul (continuous_snd.norm.pow 2))
  have hresponse : Continuous (fun pair => heightResponse (profileLapse scale) (height pair) (slope pair)) := by
    exact continuous_const.add (hlog.mul
      (continuous_const.sub (hdenominator.inv₀ (fun pair => (heightDenominator_pos _ _ _).ne'))))
  have hweight : Continuous (fun pair => fluxWeight (profileLapse scale) (height pair) (slope pair)) :=
    hlapse.div hdenominator.sqrt (fun pair => (Real.sqrt_pos.mpr (heightDenominator_pos _ _ _)).ne')
  have haxial : Continuous (fun pair => axialCoefficient (profileLapse scale) (height pair) (slope pair)) :=
    continuous_const.div (hdenominator.mul hresponse)
      (fun pair => mul_ne_zero (heightDenominator_pos _ _ _).ne'
        (heightResponse_pos _ (profileLapse_pos scale) (profileLapse_monotone hscale.le) _ _).ne')
  have hnormalized : Continuous (fun pair => normalizedSlope (profileLapse scale) (height pair) (slope pair)) :=
    hweight.smul continuous_snd
  have htrace : Continuous (fun pair : X × V => MetricContraction.trace (tensor pair.1)) :=
    MetricContraction.traceMap.continuous.comp (htensor.comp continuous_fst)
  have hquadratic : Continuous (fun pair => tensor pair.1
      (normalizedSlope (profileLapse scale) (height pair) (slope pair))
      (normalizedSlope (profileLapse scale) (height pair) (slope pair))) :=
    ((htensor.comp continuous_fst).clm_apply hnormalized).clm_apply hnormalized
  have hcoefficient : Continuous (fun pair =>
      (logarithmicSlope (profileLapse scale) (height pair) + 4) /
        heightResponse (profileLapse scale) (height pair) (slope pair)) :=
    (hlog.add continuous_const).div hresponse (fun pair =>
      (heightResponse_pos _ (profileLapse_pos scale) (profileLapse_monotone hscale.le) _ _).ne')
  exact (htrace.sub (hcoefficient.mul hquadratic)).sub
    (((hweight.mul hlog).mul haxial).mul ((hgradient.comp continuous_fst).inner continuous_snd))

omit [TopologicalSpace X] in
theorem profileTensorSource_bound (scale : ℝ) (hscale : 0 < scale)
    (prescribed : X → ℝ) (tensor : X → V →L[ℝ] V →L[ℝ] ℝ)
    (prescribedGradient : X → V) (tensorBound gradientBound : ℝ)
    (htensorBound : 0 ≤ tensorBound) (hgradientBound : 0 ≤ gradientBound)
    (htensor : ∀ point, ‖tensor point‖ ≤ tensorBound)
    (hgradient : ∀ point, ‖prescribedGradient point‖ ≤ gradientBound)
    (point : X) (slope : V) :
    |profileTensorSource scale hscale prescribed tensor prescribedGradient point slope| ≤
      (Module.finrank ℝ V + 1) * tensorBound + scale * gradientBound := by
  let height := profileHeight scale hscale (prescribed point, slope)
  have htensorQuadratic (vector : V) : |tensor point vector vector| ≤ tensorBound * ‖vector‖ ^ 2 := by
    have h := ((tensor point).le_opNorm₂ vector vector).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (htensor point) (norm_nonneg vector)) (norm_nonneg vector))
    simpa only [Real.norm_eq_abs, pow_two, mul_assoc] using h
  have htrace := coupledTensorTrace_abs_le (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) height slope (tensor point) tensorBound htensorBound htensorQuadratic
  have hslope : logarithmicSlope (profileLapse scale) height ≤ scale := by
    rw [logarithmicSlope_profileLapse]
    exact (profileSlope_bounds hscale.le height).2
  have hdrift := prescribedValueTerm_abs_le (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) height slope (prescribedGradient point) scale hslope
  exact (abs_sub _ _).trans (add_le_add htrace
    (hdrift.trans (mul_le_mul_of_nonneg_left (hgradient point) hscale.le)))

end

end JSPPenrose.CoupledWarp
