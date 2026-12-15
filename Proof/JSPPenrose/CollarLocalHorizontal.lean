module

public import JSPPenrose.CollarHorizontalBounds
public import JSPPenrose.CollarProfileExtension

/-!
Horizontal collar estimates for profiles defined on an actual open chart
domain. A cutoff extension is used only inside the proof. The conclusion
concerns the original time primitive and its original spatial derivatives.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval ContDiff

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_uniform_local_horizontal_C2_primitive_bound
    (profile : P → E → ℝ) {parameters : Set P} {points : Set E} {domain : Set (P × E)}
    (hparameters : IsCompact parameters) (hpoints : IsCompact points)
    (hdomain : IsOpen domain) (hinside : parameters ×ˢ points ⊆ domain)
    (hsmooth : ∀ pair ∈ domain, ContDiffAt ℝ ∞ (Function.uncurry profile) pair) :
    ∃ constant : ℝ, 0 < constant ∧ ∀ curve : ℝ → P, ContDiff ℝ ∞ curve →
      (∀ time ∈ Icc (0 : ℝ) 1, curve time ∈ parameters) →
      ∀ scale : ℝ, 0 ≤ scale → ∀ time ∈ Icc (0 : ℝ) 1, ∀ point ∈ points,
        ‖scaledTimePrimitive profile curve scale time point‖ ≤ scale * constant ∧
        ‖fderiv ℝ (scaledTimePrimitive profile curve scale time) point‖ ≤ scale * constant ∧
        ‖fderiv ℝ (fderiv ℝ (scaledTimePrimitive profile curve scale time)) point‖ ≤
          scale * constant := by
  obtain ⟨extension, neighborhood, hextension, hopen, hcontains, _hsubdomain, hequal⟩ :=
    exists_profile_extension_near_compact profile hparameters hpoints hdomain hinside hsmooth
  obtain ⟨constant, hconstant, hbound⟩ :=
    exists_uniform_horizontal_C2_primitive_bound extension hextension hparameters hpoints
  refine ⟨constant, hconstant, ?_⟩
  intro curve hcurve hcurveRange scale hscale time htime point hpoint
  have hsingle : parameters ×ˢ ({point} : Set E) ⊆ neighborhood := by
    intro pair hpair
    have hsame : pair.2 = point := mem_singleton_iff.mp hpair.2
    exact hcontains ⟨hpair.1, by simpa only [hsame] using hpoint⟩
  obtain ⟨parameterOpen, spatialOpen, hparameterOpen, hspatialOpen,
      hparameterContains, hspatialContains, htube⟩ :=
    generalized_tube_lemma hparameters (show IsCompact ({point} : Set E) from isCompact_singleton)
      hopen hsingle
  have hprimitiveNear : scaledTimePrimitive extension curve scale time =ᶠ[𝓝 point]
      scaledTimePrimitive profile curve scale time := by
    filter_upwards [hspatialOpen.mem_nhds (hspatialContains (mem_singleton point))] with other hother
    change (-scale) • timePrimitive (fun parameter => extension (curve parameter)) time other =
      (-scale) • timePrimitive (fun parameter => profile (curve parameter)) time other
    apply congrArg (fun value : ℝ => (-scale) • value)
    change (∫ parameter in (0 : ℝ)..time, extension (curve parameter) other) =
      ∫ parameter in (0 : ℝ)..time, profile (curve parameter) other
    apply intervalIntegral.integral_congr
    intro parameter hparameter
    rw [uIcc_of_le htime.1] at hparameter
    exact hequal (show (curve parameter, other) ∈ neighborhood from
      htube ⟨hparameterContains (hcurveRange parameter
        ⟨hparameter.1, hparameter.2.trans htime.2⟩), hother⟩)
  have h := hbound curve hcurve hcurveRange scale hscale time htime point hpoint
  rw [hprimitiveNear.eq_of_nhds, hprimitiveNear.fderiv_eq,
    hprimitiveNear.fderiv.fderiv_eq] at h
  exact h

theorem exists_uniform_small_local_horizontal_C2_primitive
    (profile : P → E → ℝ) {parameters : Set P} {points : Set E} {domain : Set (P × E)}
    (hparameters : IsCompact parameters) (hpoints : IsCompact points)
    (hdomain : IsOpen domain) (hinside : parameters ×ˢ points ⊆ domain)
    (hsmooth : ∀ pair ∈ domain, ContDiffAt ℝ ∞ (Function.uncurry profile) pair)
    (error : ℝ) (herror : 0 < error) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ curve : ℝ → P, ContDiff ℝ ∞ curve →
      (∀ time ∈ Icc (0 : ℝ) 1, curve time ∈ parameters) →
      ∀ scale : ℝ, 0 ≤ scale → scale < threshold →
        ∀ time ∈ Icc (0 : ℝ) 1, ∀ point ∈ points,
          ‖scaledTimePrimitive profile curve scale time point‖ < error ∧
          ‖fderiv ℝ (scaledTimePrimitive profile curve scale time) point‖ < error ∧
          ‖fderiv ℝ (fderiv ℝ (scaledTimePrimitive profile curve scale time)) point‖ < error := by
  obtain ⟨constant, hconstant, hbound⟩ :=
    exists_uniform_local_horizontal_C2_primitive_bound profile hparameters hpoints hdomain hinside hsmooth
  refine ⟨error / constant, div_pos herror hconstant, ?_⟩
  intro curve hcurve hcurveRange scale hscale hscaleSmall time htime point hpoint
  have hproduct : scale * constant < error := (lt_div_iff₀ hconstant).mp hscaleSmall
  have h := hbound curve hcurve hcurveRange scale hscale time htime point hpoint
  exact ⟨h.1.trans_lt hproduct, h.2.1.trans_lt hproduct, h.2.2.trans_lt hproduct⟩

end

end JSPPenrose.CollarConstraint
