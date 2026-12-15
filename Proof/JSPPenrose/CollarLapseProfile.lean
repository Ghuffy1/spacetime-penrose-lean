module

public import JSPPenrose.CollarHorizontalBounds

/-!
The collar integrand combines a lapse profile with the affine interpolation
between the original tangential coefficient and its terminal constant.
The two interpolation parameters remain independent in the compact bounds.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def lapseCoefficientProfile (lapse : ℝ → E → ℝ) (initial : E → ℝ)
    (terminal : ℝ) (parameter : ℝ × ℝ) (point : E) : ℝ :=
  lapse parameter.1 point *
    (initial point + parameter.2 * (terminal - initial point))

theorem lapseCoefficientProfile_smooth (lapse : ℝ → E → ℝ) (initial : E → ℝ)
    (terminal : ℝ) (hlapse : ContDiff ℝ ∞ (Function.uncurry lapse))
    (hinitial : ContDiff ℝ ∞ initial) :
    ContDiff ℝ ∞ (Function.uncurry (lapseCoefficientProfile lapse initial terminal)) := by
  have hlapseProfile : ContDiff ℝ ∞
      (fun pair : (ℝ × ℝ) × E => lapse pair.1.1 pair.2) :=
    hlapse.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hinitialProfile : ContDiff ℝ ∞
      (fun pair : (ℝ × ℝ) × E => initial pair.2) :=
    hinitial.comp contDiff_snd
  exact hlapseProfile.mul (hinitialProfile.add
    (contDiff_fst.snd.mul (contDiff_const.sub hinitialProfile)))

def horizontalCollarFactor (lapse : ℝ → E → ℝ) (initial : E → ℝ) (terminal : ℝ)
    (lapseCutoff coefficientCutoff : ℝ → ℝ) (scale time : ℝ) (point : E) : ℝ :=
  scaledTimePrimitive (lapseCoefficientProfile lapse initial terminal)
    (fun parameter => (lapseCutoff parameter, coefficientCutoff parameter)) scale time point

theorem exists_uniform_horizontalCollarFactor_C2_bound
    (lapse : ℝ → E → ℝ) (initial : E → ℝ) (terminal : ℝ)
    (hlapse : ContDiff ℝ ∞ (Function.uncurry lapse)) (hinitial : ContDiff ℝ ∞ initial)
    {points : Set E} (hpoints : IsCompact points) :
    ∃ constant : ℝ, 0 < constant ∧ ∀ lapseCutoff coefficientCutoff : ℝ → ℝ,
      ContDiff ℝ ∞ lapseCutoff → ContDiff ℝ ∞ coefficientCutoff →
      (∀ time ∈ Icc (0 : ℝ) 1, lapseCutoff time ∈ Icc (0 : ℝ) 1) →
      (∀ time ∈ Icc (0 : ℝ) 1, coefficientCutoff time ∈ Icc (0 : ℝ) 1) →
      ∀ scale : ℝ, 0 ≤ scale → ∀ time ∈ Icc (0 : ℝ) 1, ∀ point ∈ points,
        ‖horizontalCollarFactor lapse initial terminal lapseCutoff coefficientCutoff scale time point‖ ≤
          scale * constant ∧
        ‖fderiv ℝ (horizontalCollarFactor lapse initial terminal
          lapseCutoff coefficientCutoff scale time) point‖ ≤ scale * constant ∧
        ‖fderiv ℝ (fderiv ℝ (horizontalCollarFactor lapse initial terminal
          lapseCutoff coefficientCutoff scale time)) point‖ ≤ scale * constant := by
  obtain ⟨constant, hconstant, hbound⟩ := exists_uniform_horizontal_C2_primitive_bound
    (lapseCoefficientProfile lapse initial terminal)
    (lapseCoefficientProfile_smooth lapse initial terminal hlapse hinitial)
    (isCompact_Icc.prod isCompact_Icc) hpoints
  refine ⟨constant, hconstant, ?_⟩
  intro lapseCutoff coefficientCutoff hlapseCutoff hcoefficientCutoff hlapseRange hcoefficientRange
  exact hbound (fun parameter => (lapseCutoff parameter, coefficientCutoff parameter))
    (hlapseCutoff.prodMk hcoefficientCutoff)
    (fun time htime => ⟨hlapseRange time htime, hcoefficientRange time htime⟩)

theorem horizontalCollarFactor_initial (lapse : ℝ → E → ℝ) (initial : E → ℝ)
    (terminal : ℝ) (lapseCutoff coefficientCutoff : ℝ → ℝ) (scale : ℝ) (point : E) :
    horizontalCollarFactor lapse initial terminal lapseCutoff coefficientCutoff scale 0 point = 0 := by
  simp only [horizontalCollarFactor, scaledTimePrimitive, timePrimitive_zero, smul_zero]

theorem horizontalCollarFactor_time_derivative
    (lapse : ℝ → E → ℝ) (initial : E → ℝ) (terminal : ℝ)
    (hlapse : ContDiff ℝ ∞ (Function.uncurry lapse)) (hinitial : ContDiff ℝ ∞ initial)
    (lapseCutoff coefficientCutoff : ℝ → ℝ)
    (hlapseCutoff : ContDiff ℝ ∞ lapseCutoff)
    (hcoefficientCutoff : ContDiff ℝ ∞ coefficientCutoff) (scale time : ℝ) (point : E) :
    HasDerivAt
      (fun other => horizontalCollarFactor lapse initial terminal
        lapseCutoff coefficientCutoff scale other point)
      (-scale * lapse (lapseCutoff time) point *
        (initial point + coefficientCutoff time * (terminal - initial point))) time := by
  have hprofile := lapseCoefficientProfile_smooth lapse initial terminal hlapse hinitial
  have hintegrand : ContDiff ℝ ∞ (fun pair : ℝ × E =>
      lapseCoefficientProfile lapse initial terminal
        (lapseCutoff pair.1, coefficientCutoff pair.1) pair.2) :=
    hprofile.comp (((hlapseCutoff.prodMk hcoefficientCutoff).comp contDiff_fst).prodMk contDiff_snd)
  have h := (timePrimitive_hasDerivAt
    (fun parameter => lapseCoefficientProfile lapse initial terminal
      (lapseCutoff parameter, coefficientCutoff parameter)) hintegrand time point).const_smul (-scale)
  simpa +instances only [horizontalCollarFactor, scaledTimePrimitive, lapseCoefficientProfile,
    Pi.smul_apply, smul_eq_mul, mul_assoc] using! h

end

end JSPPenrose.CollarConstraint
