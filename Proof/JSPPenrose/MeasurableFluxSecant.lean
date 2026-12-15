module

public import JSPPenrose.SecantEllipticOperator
public import JSPPenrose.NonlinearFluxDifference

/-!
The translated nonlinear flux decomposes into a measurable uniformly
elliptic matrix times the translated gradient and a spatial error.
The spatial error has the same Lp integrability as the original gradient.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def translatedSecantMatrix (ellipticity : ℝ) (flux : V → V → V)
    (gradient : V → V) (shift : V) (point : V) : V →L[ℝ] V :=
  secantEllipticOperator ellipticity (gradient (point + shift) - gradient point)
    (flux (point + shift) (gradient (point + shift)) - flux (point + shift) (gradient point))

def translatedSpatialError (flux : V → V → V) (gradient : V → V)
    (shift : V) (step : ℝ) (point : V) : V :=
  step⁻¹ • (flux (point + shift) (gradient point) - flux point (gradient point))

theorem translated_flux_secant_identity
    (ellipticity : ℝ) (flux : V → V → V) (gradient : V → V) (shift : V) (step : ℝ) (point : V) :
    step⁻¹ • (flux (point + shift) (gradient (point + shift)) - flux point (gradient point)) =
      translatedSecantMatrix ellipticity flux gradient shift point
        (step⁻¹ • (gradient (point + shift) - gradient point)) +
          translatedSpatialError flux gradient shift step point := by
  have hrealize := secantEllipticOperator_apply_difference ellipticity
    (gradient (point + shift) - gradient point)
    (flux (point + shift) (gradient (point + shift)) - flux (point + shift) (gradient point))
    (fun hzero => by rw [sub_eq_zero.mp hzero, sub_self])
  dsimp only [translatedSecantMatrix, translatedSpatialError]
  rw [map_smul, hrealize]
  simp only [smul_sub]
  abel

theorem translatedSecantMatrix_bounds
    (ellipticity bound : ℝ) (hellipticity : 0 ≤ ellipticity) (hbound : 0 ≤ bound)
    (hellipticityBound : ellipticity ≤ bound) (flux : V → V → V) (gradient : V → V)
    (shift point : V)
    (hmonotone : ∀ first second,
      ellipticity * ‖first - second‖ ^ 2 ≤
        inner ℝ (flux (point + shift) first - flux (point + shift) second) (first - second))
    (hlipschitz : ∀ first second,
      ‖flux (point + shift) first - flux (point + shift) second‖ ≤ bound * ‖first - second‖) :
    (∀ vector, ellipticity * ‖vector‖ ^ 2 ≤
      inner ℝ (translatedSecantMatrix ellipticity flux gradient shift point vector) vector) ∧
      ‖translatedSecantMatrix ellipticity flux gradient shift point‖ ≤ 3 * bound := by
  exact ⟨secantEllipticOperator_coercive ellipticity _ _ (hmonotone _ _),
    secantEllipticOperator_norm_le ellipticity bound hellipticity hbound hellipticityBound _ _
      (hlipschitz _ _)⟩

theorem translatedSpatialError_norm_le
    (flux : V → V → V) (gradient : V → V) (shift point : V) (step : ℝ) (hstep : step ≠ 0)
    (constant : ℝ) (hspatial : ‖flux (point + shift) (gradient point) - flux point (gradient point)‖ ≤
      constant * |step| * ‖gradient point‖) :
    ‖translatedSpatialError flux gradient shift step point‖ ≤ constant * ‖gradient point‖ := by
  rw [translatedSpatialError, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |step⁻¹| * (constant * |step| * ‖gradient point‖) :=
      mul_le_mul_of_nonneg_left hspatial (abs_nonneg _)
    _ = constant * ‖gradient point‖ := by
      rw [abs_inv]
      have hnonzero : |step| ≠ 0 := abs_ne_zero.mpr hstep
      field_simp [hnonzero]
      <;> ring

section Measurable

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem measurable_translatedSecantMatrix
    (ellipticity : ℝ) {flux : V → V → V}
    (hflux : Measurable (Function.uncurry flux)) {gradient : V → V} (hgradient : Measurable gradient)
    (shift : V) : Measurable (translatedSecantMatrix ellipticity flux gradient shift) := by
  have hshift : Measurable (fun point : V => point + shift) := measurable_add_const shift
  have hgradientShift := hgradient.comp hshift
  have hfirst : Measurable (fun point => flux (point + shift) (gradient (point + shift))) :=
    hflux.comp (hshift.prodMk hgradientShift)
  have hsecond : Measurable (fun point => flux (point + shift) (gradient point)) :=
    hflux.comp (hshift.prodMk hgradient)
  exact (measurable_secantEllipticOperator ellipticity).comp
    ((hgradientShift.sub hgradient).prodMk (hfirst.sub hsecond))

theorem measurable_translatedSpatialError
    {flux : V → V → V} (hflux : Measurable (Function.uncurry flux))
    {gradient : V → V} (hgradient : Measurable gradient) (shift : V) (step : ℝ) :
    Measurable (translatedSpatialError flux gradient shift step) := by
  have hshift : Measurable (fun point : V => point + shift) := measurable_add_const shift
  have hfirst : Measurable (fun point => flux (point + shift) (gradient point)) :=
    hflux.comp (hshift.prodMk hgradient)
  have hsecond : Measurable (fun point => flux point (gradient point)) :=
    hflux.comp (measurable_id.prodMk hgradient)
  exact (hfirst.sub hsecond).const_smul step⁻¹

theorem translatedSpatialError_memLp
    {measure : Measure V} {exponent : ℝ≥0∞}
    {flux : V → V → V} (hflux : Measurable (Function.uncurry flux))
    {gradient : V → V} (hgradient : Measurable gradient) (hgradientLp : MemLp gradient exponent measure)
    (shift : V) (step : ℝ) (hstep : step ≠ 0) (constant : ℝ)
    (hspatial : ∀ᵐ point ∂measure,
      ‖flux (point + shift) (gradient point) - flux point (gradient point)‖ ≤
        constant * |step| * ‖gradient point‖) :
    MemLp (translatedSpatialError flux gradient shift step) exponent measure := by
  apply hgradientLp.of_le_mul (c := constant)
    (measurable_translatedSpatialError hflux hgradient shift step).aestronglyMeasurable
  exact hspatial.mono fun point hpoint => translatedSpatialError_norm_le
    flux gradient shift point step hstep constant hpoint

end Measurable

end

end JSPPenrose
