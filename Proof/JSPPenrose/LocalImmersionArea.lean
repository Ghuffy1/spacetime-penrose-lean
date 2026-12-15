module

public import JSPPenrose.HausdorffVolume
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
An injective strict differential gives a nearly isometric comparison
between the image of a local immersion and its tangent-plane image.
The resulting Hausdorff measure estimates use the exact linear volume
factor and have arbitrarily small multiplicative errors.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.GeometricMeasure

noncomputable section

open Filter Function Set
open scoped Topology ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_immersion_linear_comparison {function : E → F} {derivative : E →L[ℝ] F}
    {center : E} (hderivative : HasStrictFDerivAt function derivative center)
    (hinjective : Injective derivative) {factor : ℝ≥0} (hfactor : 1 < factor) :
    ∃ neighborhood ∈ 𝓝 center, InjOn function neighborhood ∧
      ∀ first ∈ neighborhood, ∀ second ∈ neighborhood,
        ‖function first - function second‖ ≤ factor * ‖derivative first - derivative second‖ ∧
          ‖derivative first - derivative second‖ ≤ factor * ‖function first - function second‖ := by
  obtain ⟨inverseBound, hinverseBound, hlinearBound⟩ :=
    derivative.toLinearMap.injective_iff_antilipschitz.mp hinjective
  have hinverseBoundReal : (0 : ℝ) < inverseBound := by exact_mod_cast hinverseBound
  have hfactorReal : (1 : ℝ) < factor := by exact_mod_cast hfactor
  have hfactorPositive : (0 : ℝ) < factor := zero_lt_one.trans hfactorReal
  let error : ℝ≥0 := ⟨((factor : ℝ) - 1) / ((factor : ℝ) * inverseBound), by positivity⟩
  have herrorPositive : 0 < error := by
    change 0 < ((factor : ℝ) - 1) / ((factor : ℝ) * inverseBound)
    positivity
  have hscale : (factor : ℝ) * ((error : ℝ) * inverseBound) = factor - 1 := by
    change (factor : ℝ) *
      ((((factor : ℝ) - 1) / ((factor : ℝ) * (inverseBound : ℝ))) *
        (inverseBound : ℝ)) = (factor : ℝ) - 1
    field_simp [hfactorPositive.ne', hinverseBoundReal.ne'] <;> ring
  obtain ⟨neighborhood, hneighborhood, happroximation⟩ :=
    hderivative.approximates_deriv_on_nhds (Or.inr herrorPositive)
  have hcomparison (first : E) (hfirst : first ∈ neighborhood)
      (second : E) (hsecond : second ∈ neighborhood) :
      ‖function first - function second‖ ≤ factor * ‖derivative first - derivative second‖ ∧
        ‖derivative first - derivative second‖ ≤ factor * ‖function first - function second‖ := by
    have hlinear : ‖first - second‖ ≤
        inverseBound * ‖derivative first - derivative second‖ := by
      simpa only [dist_eq_norm, ContinuousLinearMap.coe_coe] using
        hlinearBound.le_mul_dist first second
    have herror : ‖function first - function second - (derivative first - derivative second)‖ ≤
        ((error : ℝ) * inverseBound) * ‖derivative first - derivative second‖ := by
      have h := happroximation first hfirst second hsecond
      rw [map_sub] at h
      have hscaled : (error : ℝ) * ‖first - second‖ ≤
          ((error : ℝ) * (inverseBound : ℝ)) *
            ‖derivative first - derivative second‖ := by
        simpa only [mul_assoc] using
          (mul_le_mul_of_nonneg_left hlinear
            (show (0 : ℝ) ≤ (error : ℝ) from error.property))
      exact h.trans hscaled
    have hupper := norm_le_insert' (function first - function second)
      (derivative first - derivative second)
    have hlower := norm_le_insert (function first - function second)
      (derivative first - derivative second)
    have hscaledLower := mul_le_mul_of_nonneg_left (hlower.trans (add_le_add_right herror _))
      hfactorPositive.le
    have herrorProduct : (factor : ℝ) *
        (((error : ℝ) * inverseBound) * ‖derivative first - derivative second‖) =
          (factor - 1) * ‖derivative first - derivative second‖ := by
      rw [← mul_assoc, hscale]
    rw [mul_add, herrorProduct] at hscaledLower
    constructor
    · have herrorFactor : 1 + (error : ℝ) * inverseBound ≤ factor := by
        have hnonnegative : 0 ≤ (error : ℝ) * inverseBound := by positivity
        nlinarith [mul_nonneg (sub_nonneg.mpr hfactorReal.le) hnonnegative]
      calc
        ‖function first - function second‖ ≤
            ‖derivative first - derivative second‖ +
              ((error : ℝ) * inverseBound) * ‖derivative first - derivative second‖ :=
          hupper.trans (add_le_add_right herror _)
        _ = (1 + (error : ℝ) * inverseBound) * ‖derivative first - derivative second‖ := by ring
        _ ≤ factor * ‖derivative first - derivative second‖ :=
          mul_le_mul_of_nonneg_right herrorFactor (norm_nonneg _)
    · nlinarith
  refine ⟨neighborhood, hneighborhood, ?_, hcomparison⟩
  intro first hfirst second hsecond hequal
  apply hinjective
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h := (hcomparison first hfirst second hsecond).2
  rw [hequal, sub_self, norm_zero, mul_zero] at h
  exact le_antisymm h (norm_nonneg _)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

theorem exists_immersion_image_measure_comparison
    {function : E → F} {derivative : E →L[ℝ] F} {center : E}
    (hderivative : HasStrictFDerivAt function derivative center)
    (hinjective : Injective derivative) (dimension : ℕ)
    {factor : ℝ≥0} (hfactor : 1 < factor) :
    ∃ neighborhood ∈ 𝓝 center, ∀ subset ⊆ neighborhood,
      ofDimension dimension F (function '' subset) ≤
          (factor : ℝ≥0∞) ^ dimension * ofDimension dimension F (derivative '' subset) ∧
        ofDimension dimension F (derivative '' subset) ≤
          (factor : ℝ≥0∞) ^ dimension * ofDimension dimension F (function '' subset) := by
  obtain ⟨neighborhood, hneighborhood, hfunctionInjective, hcomparison⟩ :=
    exists_immersion_linear_comparison hderivative hinjective hfactor
  let forward : F → F := function ∘ invFun derivative
  let reverse : F → F := derivative ∘ invFunOn function neighborhood
  have hforward (point : E) : forward (derivative point) = function point := by
    exact congrArg function (leftInverse_invFun hinjective point)
  have hreverse (point : E) (hpoint : point ∈ neighborhood) :
      reverse (function point) = derivative point := by
    exact congrArg derivative (hfunctionInjective.leftInvOn_invFunOn hpoint)
  have hforwardLip : LipschitzOnWith factor forward (derivative '' neighborhood) := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    rintro _ ⟨first, hfirst, rfl⟩ _ ⟨second, hsecond, rfl⟩
    rw [hforward, hforward]
    exact (hcomparison first hfirst second hsecond).1
  have hreverseLip : LipschitzOnWith factor reverse (function '' neighborhood) := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    rintro _ ⟨first, hfirst, rfl⟩ _ ⟨second, hsecond, rfl⟩
    rw [hreverse first hfirst, hreverse second hsecond]
    exact (hcomparison first hfirst second hsecond).2
  refine ⟨neighborhood, hneighborhood, ?_⟩
  intro subset hsubset
  have hforwardImage : forward '' (derivative '' subset) = function '' subset := by
    rw [image_image]
    exact image_congr (fun point _ => hforward point)
  have hreverseImage : reverse '' (function '' subset) = derivative '' subset := by
    rw [image_image]
    exact image_congr (fun point hpoint => hreverse point (hsubset hpoint))
  have hfirst := lipschitzOn_image_le dimension (hforwardLip.mono (image_mono hsubset))
  have hsecond := lipschitzOn_image_le dimension (hreverseLip.mono (image_mono hsubset))
  rw [hforwardImage] at hfirst
  rw [hreverseImage] at hsecond
  simpa only [ENNReal.rpow_natCast] using And.intro hfirst hsecond

end

end JSPPenrose.GeometricMeasure

namespace JSPPenrose.GeometricMeasure

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

theorem exists_immersion_area_comparison {function : E → F} {derivative : E →L[ℝ] F}
    {center : E} (hderivative : HasStrictFDerivAt function derivative center)
    (hinjective : Injective derivative) {factor : ℝ≥0} (hfactor : 1 < factor) :
    ∃ neighborhood ∈ 𝓝 center, ∀ subset ⊆ neighborhood,
      ofDimension (Module.finrank ℝ E) F (function '' subset) ≤
          (factor : ℝ≥0∞) ^ Module.finrank ℝ E *
            (ENNReal.ofReal derivative.toLinearMap.normDet * (volume : Measure E) subset) ∧
        (ENNReal.ofReal derivative.toLinearMap.normDet * (volume : Measure E) subset) ≤
          (factor : ℝ≥0∞) ^ Module.finrank ℝ E *
            ofDimension (Module.finrank ℝ E) F (function '' subset) := by
  obtain ⟨neighborhood, hneighborhood, hcomparison⟩ :=
    exists_immersion_image_measure_comparison hderivative hinjective
      (Module.finrank ℝ E) hfactor
  refine ⟨neighborhood, hneighborhood, ?_⟩
  intro subset hsubset
  have h := hcomparison subset hsubset
  have hlinear := derivative.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume subset
  change ofDimension (Module.finrank ℝ E) F (derivative '' subset) = _ at hlinear
  rw [hlinear] at h
  exact h

theorem exists_area_comparison_of_contDiffAt {function : E → F} {center : E}
    (hsmooth : ContDiffAt ℝ 1 function center)
    (hinjective : Injective (fderiv ℝ function center)) {factor : ℝ≥0} (hfactor : 1 < factor) :
    ∃ neighborhood ∈ 𝓝 center, ∀ subset ⊆ neighborhood,
      ofDimension (Module.finrank ℝ E) F (function '' subset) ≤
          (factor : ℝ≥0∞) ^ Module.finrank ℝ E *
            (ENNReal.ofReal (fderiv ℝ function center).toLinearMap.normDet *
              (volume : Measure E) subset) ∧
        (ENNReal.ofReal (fderiv ℝ function center).toLinearMap.normDet *
            (volume : Measure E) subset) ≤
          (factor : ℝ≥0∞) ^ Module.finrank ℝ E *
            ofDimension (Module.finrank ℝ E) F (function '' subset) :=
  exists_immersion_area_comparison (hsmooth.hasStrictFDerivAt_fderiv one_ne_zero)
    hinjective hfactor

end

end JSPPenrose.GeometricMeasure
