module

public import EllipticPdes.Extension.EvenReflection
public import EllipticPdes.Extension.Patch
public import JSPPenrose.EvenExtensionH1
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
The even extension of a genuine weak H1 function on an upper half-ball
has a weak gradient on every concentric smaller ball. The proof cuts off
inside the original ball, uses the half-space weak extension theorem,
and identifies the result where the cutoff equals one. It requires no
classical differentiability of the function or of its weak gradient.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff ENNReal

namespace JSPPenrose.NeumannReflection

open EllipticPdes.Sobolev EllipticPdes.Embedding

variable {dimension : ℕ}

theorem upstream_reflection_eq (normal : Fin dimension) :
    EllipticPdes.Extension.reflectLI normal = reflection normal := rfl

theorem upstream_evenExt_eq (normal : Fin dimension) (function : CoordinateSpace dimension → ℝ) :
    EllipticPdes.Extension.evenExt normal function = evenExtension normal function := rfl

theorem upstream_evenExtGrad_eq (normal : Fin dimension)
    (gradient : Fin dimension → CoordinateSpace dimension → ℝ) :
    EllipticPdes.Extension.evenExtGrad normal gradient = gradientExtension normal gradient := rfl

theorem hasWeakGradOn_evenExtension_of_weak_upperHalfSpace
    (normal : Fin dimension) {function : CoordinateSpace dimension → ℝ}
    {gradient : Fin dimension → CoordinateSpace dimension → ℝ}
    (hfunction : IntegrableOn function (upperHalfSpace normal) volume)
    (hgradient : ∀ index, IntegrableOn (gradient index) (upperHalfSpace normal) volume)
    (hweak : HasWeakGradOn (upperHalfSpace normal) function gradient) :
    HasWeakGradOn univ (evenExtension normal function) (gradientExtension normal gradient) := by
  exact EllipticPdes.Extension.hasWeakGradOn_evenExt hfunction hgradient hweak

theorem hasWeakGradOn_evenExtension_on_innerBall
    (normal : Fin dimension) (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (outerRadius innerRadius : ℝ) (hinnerRadius : 0 < innerRadius)
    (hradii : innerRadius < outerRadius)
    {function : CoordinateSpace dimension → ℝ}
    {gradient : Fin dimension → CoordinateSpace dimension → ℝ}
    (hfunction : MemLp function 2
      (volume.restrict (Metric.ball base outerRadius ∩ upperHalfSpace normal)))
    (hgradient : ∀ index, MemLp (gradient index) 2
      (volume.restrict (Metric.ball base outerRadius ∩ upperHalfSpace normal)))
    (hweak : HasWeakGradOn (Metric.ball base outerRadius ∩ upperHalfSpace normal) function gradient) :
    HasWeakGradOn (Metric.ball base innerRadius)
      (evenExtension normal function) (gradientExtension normal gradient) := by
  let outer := Metric.ball base outerRadius
  let upper := upperHalfSpace normal
  let : IsFiniteMeasure (volume.restrict (outer ∩ upper)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (Set.inter_subset_left.trans Metric.ball_subset_closedBall)).trans_lt
      (isCompact_closedBall base outerRadius).measure_lt_top⟩
  have hfunctionIntegrable : IntegrableOn function (upper ∩ outer) volume := by
    simpa only [IntegrableOn, outer, upper, Set.inter_comm] using
      (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hfunction)
  have hgradientIntegrable (index : Fin dimension) : IntegrableOn (gradient index) (upper ∩ outer) volume := by
    simpa only [IntegrableOn, outer, upper, Set.inter_comm] using
      (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hgradient index))
  let cutoff : ContDiffBump base :=
    { rIn := innerRadius
      rOut := (innerRadius + outerRadius) / 2
      rIn_pos := hinnerRadius
      rIn_lt_rOut := by linarith }
  have hcutoffSupport : tsupport (fun point => cutoff point) ⊆ outer := by
    rw [cutoff.tsupport_eq]
    intro point hpoint
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hpoint).trans_lt (by dsimp only [cutoff]; linarith))
  let localized : CoordinateSpace dimension → ℝ := fun point => cutoff point * function point
  let localizedGradient : Fin dimension → CoordinateSpace dimension → ℝ :=
    fun index point => cutoff point * gradient index point + partialD index cutoff point * function point
  have hweakUpper : HasWeakGradOn (upper ∩ outer) function gradient := by
    simpa only [Set.inter_comm] using hweak
  have hlocalized := EllipticPdes.Extension.cutOp_spec
    (B := upper) (W := outer) (measurableSet_upperHalfSpace normal) Metric.isOpen_ball.measurableSet
    (η := fun point => cutoff point) cutoff.contDiff cutoff.hasCompactSupport hcutoffSupport
    hfunctionIntegrable hgradientIntegrable hweakUpper
  have hlocalizedWeak : HasWeakGradOn upper localized localizedGradient := hlocalized.1
  have hlocalizedFunction : IntegrableOn localized upper volume := hlocalized.2.1
  have hlocalizedGradient : ∀ index, IntegrableOn (localizedGradient index) upper volume := hlocalized.2.2
  have hreflected := HasWeakGradOn.mono (Set.subset_univ (Metric.ball base innerRadius))
    (hasWeakGradOn_evenExtension_of_weak_upperHalfSpace normal
      hlocalizedFunction hlocalizedGradient hlocalizedWeak)
  have hcutoffOne (point : CoordinateSpace dimension) (hpoint : point ∈ Metric.ball base innerRadius) :
      cutoff point = 1 := cutoff.one_of_mem_closedBall (Metric.ball_subset_closedBall hpoint)
  have hcutoffDerivative (point : CoordinateSpace dimension)
      (hpoint : point ∈ Metric.ball base innerRadius) (index : Fin dimension) :
      partialD index cutoff point = 0 := by
    have hgerm : (fun other => cutoff other) =ᶠ[𝓝 point] (fun _ => (1 : ℝ)) :=
      cutoff.eventuallyEq_one_of_mem_ball hpoint
    rw [partialD, hgerm.fderiv_eq]
    simp
  have hreflectedPoint (point : CoordinateSpace dimension)
      (hpoint : point ∈ Metric.ball base innerRadius) : reflection normal point ∈ Metric.ball base innerRadius := by
    simpa only [Metric.mem_ball, reflection_dist_center normal base hbase] using hpoint
  have hfunctionEq : evenExtension normal localized =ᵐ[volume.restrict (Metric.ball base innerRadius)]
      evenExtension normal function := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with point hpoint
    by_cases hpositive : 0 ≤ point normal
    · simp only [evenExtension, signedExtension_of_nonneg normal 1 localized hpositive,
        signedExtension_of_nonneg normal 1 function hpositive, localized, hcutoffOne point hpoint, one_mul]
    · simp only [evenExtension, signedExtension_of_neg normal 1 localized (lt_of_not_ge hpositive),
        signedExtension_of_neg normal 1 function (lt_of_not_ge hpositive), localized,
        hcutoffOne _ (hreflectedPoint point hpoint), one_mul]
  have hgradientEq (index : Fin dimension) : gradientExtension normal localizedGradient index
      =ᵐ[volume.restrict (Metric.ball base innerRadius)] gradientExtension normal gradient index := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with point hpoint
    by_cases hpositive : 0 ≤ point normal
    · simp only [gradientExtension, signedExtension_of_nonneg normal _ _ hpositive,
        localizedGradient, hcutoffOne point hpoint, hcutoffDerivative point hpoint index,
        one_mul, zero_mul, add_zero]
    · simp only [gradientExtension, signedExtension_of_neg normal _ _ (lt_of_not_ge hpositive),
        localizedGradient, hcutoffOne _ (hreflectedPoint point hpoint),
        hcutoffDerivative _ (hreflectedPoint point hpoint) index, one_mul, zero_mul, add_zero]
  exact hreflected.congr_ae hfunctionEq hgradientEq

theorem evenExtension_H1_on_innerBall_of_weakH1
    (normal : Fin dimension) (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (outerRadius innerRadius : ℝ) (hinnerRadius : 0 < innerRadius)
    (hradii : innerRadius < outerRadius)
    {function : CoordinateSpace dimension → ℝ}
    {gradient : Fin dimension → CoordinateSpace dimension → ℝ}
    (hfunction : MemLp function 2
      (volume.restrict (Metric.ball base outerRadius ∩ upperHalfSpace normal)))
    (hgradient : ∀ index, MemLp (gradient index) 2
      (volume.restrict (Metric.ball base outerRadius ∩ upperHalfSpace normal)))
    (hweak : HasWeakGradOn (Metric.ball base outerRadius ∩ upperHalfSpace normal) function gradient) :
    HasWeakGradOn (Metric.ball base innerRadius)
      (evenExtension normal function) (gradientExtension normal gradient) ∧
    ∃ hvalue : MemLp function 2
        (volume.restrict (Metric.ball base innerRadius ∩ upperHalfSpace normal)),
      ∃ hextension : MemLp (evenExtension normal function) 2
          (volume.restrict (Metric.ball base innerRadius)),
        ‖hextension.toLp (evenExtension normal function)‖ ^ 2 = 2 * ‖hvalue.toLp function‖ ^ 2 ∧
        ∀ index, ∃ hpartial : MemLp (gradient index) 2
            (volume.restrict (Metric.ball base innerRadius ∩ upperHalfSpace normal)),
          ∃ hderivative : MemLp (gradientExtension normal gradient index) 2
              (volume.restrict (Metric.ball base innerRadius)),
            ‖hderivative.toLp (gradientExtension normal gradient index)‖ ^ 2 =
              2 * ‖hpartial.toLp (gradient index)‖ ^ 2 := by
  have hsubset : Metric.ball base innerRadius ∩ upperHalfSpace normal ⊆
      Metric.ball base outerRadius ∩ upperHalfSpace normal := by
    intro point hpoint
    exact ⟨Metric.mem_ball.mpr ((Metric.mem_ball.mp hpoint.1).trans hradii), hpoint.2⟩
  have hvalue := MemLp.mono_measure (Measure.restrict_mono_set volume hsubset) hfunction
  obtain ⟨hextension, hnorm⟩ := memLp_evenExtension_norm_sq_on_ball normal innerRadius base hbase hvalue
  refine ⟨hasWeakGradOn_evenExtension_on_innerBall normal base hbase outerRadius innerRadius
    hinnerRadius hradii hfunction hgradient hweak, hvalue, hextension, hnorm, ?_⟩
  intro index
  have hpartial := MemLp.mono_measure (Measure.restrict_mono_set volume hsubset) (hgradient index)
  obtain ⟨hderivative, hderivativeNorm⟩ :=
    memLp_gradientExtension_norm_sq_on_ball normal index innerRadius base hbase gradient hpartial
  exact ⟨hpartial, hderivative, hderivativeNorm⟩

end JSPPenrose.NeumannReflection
