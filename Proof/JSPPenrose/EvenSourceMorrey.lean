module

public import JSPPenrose.LocalNeumannFluxReflection
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Even reflection retains local integrability and a uniform Morrey bound. -/

@[expose] public section

namespace JSPPenrose.NeumannReflection

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

theorem integrableOn_evenExtension_ball
    {dimension : ℕ} (normal : Fin dimension) (base : CoordinateSpace dimension)
    (hbase : base normal = 0) (radius : ℝ)
    (source : CoordinateSpace dimension → ℝ)
    (hsource : IntegrableOn source (ball base radius ∩ upperHalfSpace normal) volume) :
    IntegrableOn (evenExtension normal source) (ball base radius) volume := by
  let region := ball base radius
  have hregion : MeasurableSet region := isOpen_ball.measurableSet
  have hlocalized : IntegrableOn (region.indicator source) (upperHalfSpace normal) volume :=
    (integrableOn_indicator_iff hregion.nullMeasurableSet).mpr hsource
  have hreflected := integrable_signedExtension normal 1 hlocalized
  rw [signedExtension_indicator_ball normal 1 radius base hbase source] at hreflected
  exact (integrable_indicator_iff hregion).mp hreflected

theorem evenExtension_ofReal_ball_bound
    {dimension : ℕ} (normal : Fin dimension)
    (source : CoordinateSpace dimension → ℝ) (hsource : Measurable source)
    (center : CoordinateSpace dimension) (radius : ℝ) :
    (∫⁻ point in ball center radius, ENNReal.ofReal (evenExtension normal source point)) ≤
      (∫⁻ point in ball center radius, ENNReal.ofReal (source point)) +
        ∫⁻ point in ball (reflection normal center) radius, ENNReal.ofReal (source point) := by
  have hpoint (point : CoordinateSpace dimension) :
      ENNReal.ofReal (evenExtension normal source point) ≤
        ENNReal.ofReal (source point) + ENNReal.ofReal (source (reflection normal point)) := by
    by_cases hupper : 0 ≤ point normal
    · rw [evenExtension, signedExtension_of_nonneg normal 1 source hupper]
      exact le_add_of_nonneg_right zero_le
    · rw [evenExtension, signedExtension_of_neg normal 1 source (lt_of_not_ge hupper), one_mul]
      exact le_add_of_nonneg_left zero_le
  have hpreimage : reflection normal ⁻¹' ball (reflection normal center) radius =
      ball center radius := by
    ext point
    simp only [mem_preimage, mem_ball, (reflection normal).dist_map]
  have hchange :
      (∫⁻ point in ball center radius, ENNReal.ofReal (source (reflection normal point))) =
        ∫⁻ point in ball (reflection normal center) radius, ENNReal.ofReal (source point) := by
    have h := (reflection normal).measurePreserving.setLIntegral_comp_preimage_emb
      (reflection normal).toHomeomorph.measurableEmbedding
      (fun point => ENNReal.ofReal (source point)) (ball (reflection normal center) radius)
    rwa [hpreimage] at h
  calc
    (∫⁻ point in ball center radius, ENNReal.ofReal (evenExtension normal source point)) ≤
        ∫⁻ point in ball center radius,
          ENNReal.ofReal (source point) + ENNReal.ofReal (source (reflection normal point)) :=
      lintegral_mono hpoint
    _ = (∫⁻ point in ball center radius, ENNReal.ofReal (source point)) +
        ∫⁻ point in ball center radius, ENNReal.ofReal (source (reflection normal point)) :=
      lintegral_add_left hsource.ennreal_ofReal _
    _ = _ := by rw [hchange]

theorem evenExtension_morrey_bound
    {dimension : ℕ} (normal : Fin dimension)
    (source : CoordinateSpace dimension → ℝ) (hsource : Measurable source)
    (commonRadius coefficient exponent : ℝ) (hcoefficient : 0 ≤ coefficient)
    (hmorrey : ∀ center radius, 0 < radius → radius ≤ commonRadius →
      (∫⁻ point in ball center radius, ENNReal.ofReal (source point)) ≤
        ENNReal.ofReal (coefficient * radius ^ exponent)) :
    ∀ center radius, 0 < radius → radius ≤ commonRadius →
      (∫⁻ point in ball center radius, ENNReal.ofReal (evenExtension normal source point)) ≤
        ENNReal.ofReal ((2 * coefficient) * radius ^ exponent) := by
  intro center radius hradius hsmall
  have hnonnegative : 0 ≤ coefficient * radius ^ exponent :=
    mul_nonneg hcoefficient (Real.rpow_nonneg hradius.le _)
  calc
    (∫⁻ point in ball center radius, ENNReal.ofReal (evenExtension normal source point)) ≤
        (∫⁻ point in ball center radius, ENNReal.ofReal (source point)) +
          ∫⁻ point in ball (reflection normal center) radius, ENNReal.ofReal (source point) :=
      evenExtension_ofReal_ball_bound normal source hsource center radius
    _ ≤ ENNReal.ofReal (coefficient * radius ^ exponent) +
        ENNReal.ofReal (coefficient * radius ^ exponent) :=
      add_le_add (hmorrey center radius hradius hsmall)
        (hmorrey (reflection normal center) radius hradius hsmall)
    _ = ENNReal.ofReal ((2 * coefficient) * radius ^ exponent) := by
      rw [← ENNReal.ofReal_add hnonnegative hnonnegative]
      congr 1
      ring

end

end JSPPenrose.NeumannReflection
