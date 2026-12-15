module

public import JSPPenrose.ScalarEnergyEstimate

/-!
A fixed compactly supported cutoff turns a uniform scalar value bound
into a common local gradient L2 bound. All constants precede the scalar
function, its bound, and the normalization scale. The only regularity
required of the scalar is local C2 on the cutoff support.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

theorem integral_weighted_square_le_of_abs_le
    (weight function : SpatialPoint → ℝ) (compact : Set SpatialPoint)
    (hcompact : IsCompact compact) (hweight : ContinuousOn weight compact)
    (hweightSupport : Function.support weight ⊆ compact)
    (hweightNonnegative : ∀ point ∈ compact, 0 ≤ weight point)
    (hfunction : ContinuousOn function compact) (bound : ℝ) (hbound : 0 ≤ bound)
    (hfunctionBound : ∀ point ∈ compact, |function point| ≤ bound) :
    Integrable weight ∧ Integrable (fun point => weight point * function point ^ 2) ∧
      (∫ point, weight point * function point ^ 2) ≤ bound ^ 2 * (∫ point, weight point) := by
  have hweightIntegrable := integrable_of_tsupport_subset_compact weight compact
    hcompact hweight hweightSupport
  have hproductSupport : Function.support (fun point => weight point * function point ^ 2) ⊆ compact := by
    intro point hpoint
    apply hweightSupport
    intro hzero
    exact hpoint (by simp only [hzero, zero_mul])
  have hproductIntegrable := integrable_of_tsupport_subset_compact
    (fun point => weight point * function point ^ 2) compact hcompact
    (hweight.mul (hfunction.pow 2)) hproductSupport
  refine ⟨hweightIntegrable, hproductIntegrable, ?_⟩
  have hpointwise (point : SpatialPoint) :
      weight point * function point ^ 2 ≤ bound ^ 2 * weight point := by
    by_cases hpoint : point ∈ compact
    · have hsquare : function point ^ 2 ≤ bound ^ 2 := by
        simpa only [sq_abs] using
          (sq_le_sq₀ (abs_nonneg (function point)) hbound).mpr (hfunctionBound point hpoint)
      calc
        weight point * function point ^ 2 ≤ weight point * bound ^ 2 :=
          mul_le_mul_of_nonneg_left hsquare (hweightNonnegative point hpoint)
        _ = bound ^ 2 * weight point := mul_comm _ _
    · have hzero : weight point = 0 := by
        by_contra hnonzero
        exact hpoint (hweightSupport hnonzero)
      simp only [hzero, zero_mul, mul_zero, le_refl]
  have hintegral := integral_mono hproductIntegrable (hweightIntegrable.const_mul (bound ^ 2)) hpointwise
  simpa only [integral_const_mul] using hintegral

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_uniform_cutoff_gradient_L2_bound
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (drift regularizer forcing : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (cutoff : SpatialPoint → ℝ) (hcutoff : ContDiff ℝ 2 cutoff)
    (hsupport : HasCompactSupport cutoff) (hnonempty : (tsupport cutoff).Nonempty)
    (htarget : tsupport cutoff ⊆ coordinateChart.chart.target) :
    ∃ constant ≥ (0 : ℝ), ∀ function : M → ℝ, ∀ scale bound : ℝ,
      0 ≤ bound → |scale| ≤ 1 →
      (∀ point ∈ tsupport cutoff,
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (coordinateChart.chart.symm point)) →
      (∀ point ∈ tsupport cutoff,
        -data.laplacian function (coordinateChart.chart.symm point) =
          data.regularizedLaplacianSource function drift (fun other => scale * regularizer other)
            (fun other => scale * forcing other) (coordinateChart.chart.symm point)) →
      (∀ point ∈ tsupport cutoff, |function (coordinateChart.chart.symm point)| ≤ bound) →
      Integrable (fun point => cutoff point ^ 2 *
        ‖gradient (function ∘ coordinateChart.chart.symm) point‖ ^ 2) ∧
      (∫ point, cutoff point ^ 2 * ‖gradient (function ∘ coordinateChart.chart.symm) point‖ ^ 2) ≤
        constant * (1 + bound ^ 2) := by
  obtain ⟨ellipticity, hellipticity, valueConstant, hvalueConstant, cutoffConstant, hcutoffConstant,
    forcingConstant, hforcingConstant, henergy⟩ :=
    coordinateChart.exists_scaled_regularized_cutoff_energy_bound data drift regularizer forcing
      hdrift hregularizer hforcing cutoff hcutoff hsupport hnonempty htarget
  have hcutoffGradient : Continuous (gradient cutoff) := by
    change Continuous (fun point =>
      (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ cutoff point))
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp
      (hcutoff.continuous_fderiv (by norm_num))
  have hcutoffWeightSupport : Function.support (fun point => cutoff point ^ 2) ⊆ tsupport cutoff := by
    intro point hpoint
    by_contra houtside
    exact hpoint (by simp only [image_eq_zero_of_notMem_tsupport houtside, zero_pow two_ne_zero])
  have hgradientWeightSupport : Function.support (fun point => ‖gradient cutoff point‖ ^ 2) ⊆
      tsupport cutoff := by
    intro point hpoint
    by_contra houtside
    have hzero : gradient cutoff point = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport ℝ houtside, map_zero]
    exact hpoint (by simp only [hzero, norm_zero, zero_pow two_ne_zero])
  let cutoffMass := ∫ point, cutoff point ^ 2
  let cutoffGradientMass := ∫ point, ‖gradient cutoff point‖ ^ 2
  have hcutoffMass : 0 ≤ cutoffMass := integral_nonneg fun point => sq_nonneg (cutoff point)
  have hcutoffGradientMass : 0 ≤ cutoffGradientMass := integral_nonneg fun point => sq_nonneg _
  let numerator := valueConstant * cutoffMass + cutoffConstant * cutoffGradientMass +
    forcingConstant * cutoffMass
  have hnumerator : 0 ≤ numerator :=
    add_nonneg (add_nonneg (mul_nonneg hvalueConstant hcutoffMass)
      (mul_nonneg hcutoffConstant hcutoffGradientMass)) (mul_nonneg hforcingConstant hcutoffMass)
  let constant := numerator / (ellipticity / 2)
  have hhalf : 0 < ellipticity / 2 := by positivity
  refine ⟨constant, div_nonneg hnumerator hhalf.le, ?_⟩
  intro function scale bound hbound hscale hfunction hequation hfunctionBound
  let coordinate := function ∘ coordinateChart.chart.symm
  have hcoordinate : ContinuousOn coordinate (tsupport cutoff) := by
    intro point hpoint
    exact (coordinateChart.scalar_contDiffAt_of_contMDiffAt_two function (htarget hpoint)
      (hfunction point hpoint)).continuousAt.continuousWithinAt
  have hcoordinateGradient : ContinuousOn (gradient coordinate) (tsupport cutoff) := by
    intro point hpoint
    change ContinuousWithinAt
      (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ coordinate other))
      (tsupport cutoff) point
    have hregular := coordinateChart.scalar_contDiffAt_of_contMDiffAt_two function (htarget hpoint)
      (hfunction point hpoint)
    exact ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuousAt.comp
      (hregular.continuousAt_fderiv (by norm_num))).continuousWithinAt
  obtain ⟨_, _, hvalueIntegral⟩ := integral_weighted_square_le_of_abs_le
    (fun point => cutoff point ^ 2) coordinate (tsupport cutoff) hsupport
    (hcutoff.continuous.pow 2).continuousOn hcutoffWeightSupport
    (fun point _ => sq_nonneg _) hcoordinate bound hbound hfunctionBound
  obtain ⟨_, _, hcutoffIntegral⟩ := integral_weighted_square_le_of_abs_le
    (fun point => ‖gradient cutoff point‖ ^ 2) coordinate (tsupport cutoff) hsupport
    (hcutoffGradient.norm.pow 2).continuousOn hgradientWeightSupport
    (fun point _ => sq_nonneg _) hcoordinate bound hbound hfunctionBound
  have hgradientIntegrable : Integrable (fun point => cutoff point ^ 2 * ‖gradient coordinate point‖ ^ 2) :=
    integrable_of_tsupport_subset_compact _ _ hsupport
      ((hcutoff.continuous.pow 2).continuousOn.mul (hcoordinateGradient.norm.pow 2)) (by
        intro point hpoint
        by_contra houtside
        exact hpoint (by simp only [image_eq_zero_of_notMem_tsupport houtside,
          zero_pow two_ne_zero, zero_mul]))
  refine ⟨hgradientIntegrable, ?_⟩
  have hestimate := henergy function scale hscale hfunction hequation
  have hcutoffIntegral' : (∫ point, coordinate point ^ 2 * ‖gradient cutoff point‖ ^ 2) ≤
      bound ^ 2 * cutoffGradientMass := by
    calc
      _ = ∫ point, ‖gradient cutoff point‖ ^ 2 * coordinate point ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun point => mul_comm _ _
      _ ≤ _ := hcutoffIntegral
  have hcombined : ellipticity / 2 *
      (∫ point, cutoff point ^ 2 * ‖gradient coordinate point‖ ^ 2) ≤
        (valueConstant * cutoffMass + cutoffConstant * cutoffGradientMass) * bound ^ 2 +
          forcingConstant * cutoffMass := by
    calc
      _ ≤ valueConstant * (∫ point, cutoff point ^ 2 * coordinate point ^ 2) +
          cutoffConstant * (∫ point, coordinate point ^ 2 * ‖gradient cutoff point‖ ^ 2) +
          forcingConstant * cutoffMass := hestimate
      _ ≤ valueConstant * (bound ^ 2 * cutoffMass) +
          cutoffConstant * (bound ^ 2 * cutoffGradientMass) + forcingConstant * cutoffMass :=
        add_le_add_left
          (add_le_add (mul_le_mul_of_nonneg_left hvalueIntegral hvalueConstant)
            (mul_le_mul_of_nonneg_left hcutoffIntegral' hcutoffConstant)) _
      _ = _ := by ring
  have htotal : (valueConstant * cutoffMass + cutoffConstant * cutoffGradientMass) * bound ^ 2 +
      forcingConstant * cutoffMass ≤ numerator * (1 + bound ^ 2) := by
    dsimp only [numerator]
    nlinarith only [mul_nonneg hvalueConstant hcutoffMass,
      mul_nonneg hcutoffConstant hcutoffGradientMass,
      mul_nonneg (mul_nonneg hforcingConstant hcutoffMass) (sq_nonneg bound)]
  have hfinal := hcombined.trans htotal
  calc
    _ ≤ numerator * (1 + bound ^ 2) / (ellipticity / 2) :=
      (le_div_iff₀' hhalf).mpr hfinal
    _ = constant * (1 + bound ^ 2) := by dsimp only [constant]; ring

theorem exists_uniform_cutoff_gradient_L2_bound_for_sequence
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (drift regularizer forcing : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (cutoff : SpatialPoint → ℝ) (hcutoff : ContDiff ℝ 2 cutoff)
    (hsupport : HasCompactSupport cutoff) (hnonempty : (tsupport cutoff).Nonempty)
    (htarget : tsupport cutoff ⊆ coordinateChart.chart.target)
    (sequence : ℕ → M → ℝ) (scale : ℕ → ℝ) (bound : ℝ) (hbound : 0 ≤ bound)
    (hscale : ∀ index, |scale index| ≤ 1)
    (hfunction : ∀ index point, point ∈ tsupport cutoff →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) (coordinateChart.chart.symm point))
    (hequation : ∀ index point, point ∈ tsupport cutoff →
      -data.laplacian (sequence index) (coordinateChart.chart.symm point) =
        data.regularizedLaplacianSource (sequence index) drift
          (fun other => scale index * regularizer other) (fun other => scale index * forcing other)
          (coordinateChart.chart.symm point))
    (hfunctionBound : ∀ index point, point ∈ tsupport cutoff →
      |sequence index (coordinateChart.chart.symm point)| ≤ bound) :
    ∃ constant ≥ (0 : ℝ), ∀ index,
      Integrable (fun point => cutoff point ^ 2 *
        ‖gradient (sequence index ∘ coordinateChart.chart.symm) point‖ ^ 2) ∧
      (∫ point, cutoff point ^ 2 * ‖gradient (sequence index ∘ coordinateChart.chart.symm) point‖ ^ 2) ≤
        constant := by
  obtain ⟨constant, hconstant, hestimate⟩ := coordinateChart.exists_uniform_cutoff_gradient_L2_bound
    data drift regularizer forcing hdrift hregularizer hforcing cutoff hcutoff hsupport hnonempty htarget
  refine ⟨constant * (1 + bound ^ 2), mul_nonneg hconstant (by positivity), ?_⟩
  intro index
  exact hestimate (sequence index) (scale index) bound hbound (hscale index)
    (hfunction index) (hequation index) (hfunctionBound index)

end SmoothCoordinateChart

end

end JSPPenrose
