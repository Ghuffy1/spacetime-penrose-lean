module

public import JSPPenrose.ScalarLocalH1Bound
public import Mathlib.MeasureTheory.Function.L2Space

/-!
The local gradient estimate bounds the density-weighted nonlinear source
in L2. Restricting to a measurable region on which the fixed cutoff is
one gives an actual L2 datum with a uniform norm bound. The constants
precede the scalar function, its value bound, and the normalization scale.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

theorem source_square_le_of_linear_growth
    (source gradientSize driftBound forcingBound : ℝ)
    (hgradient : 0 ≤ gradientSize) (hdrift : 0 ≤ driftBound) (hforcing : 0 ≤ forcingBound)
    (hsource : |source| ≤ driftBound * gradientSize + forcingBound) :
    source ^ 2 ≤ 2 * driftBound ^ 2 * gradientSize ^ 2 + 2 * forcingBound ^ 2 := by
  have hgrowth : 0 ≤ driftBound * gradientSize + forcingBound :=
    add_nonneg (mul_nonneg hdrift hgradient) hforcing
  have hsquare : source ^ 2 ≤ (driftBound * gradientSize + forcingBound) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg source) hgrowth).mpr hsource
  have hcross := sq_nonneg (driftBound * gradientSize - forcingBound)
  nlinarith only [hsquare, hcross]

theorem weighted_source_square_integral_le
    (source gradientSize cutoff : SpatialPoint → ℝ)
    (hcutoff : Continuous cutoff) (hsupport : HasCompactSupport cutoff)
    (hsource : ContinuousOn source (tsupport cutoff))
    (hgradient : ContinuousOn gradientSize (tsupport cutoff))
    (driftBound forcingBound : ℝ) (hdrift : 0 ≤ driftBound) (hforcing : 0 ≤ forcingBound)
    (hgradientNonnegative : ∀ point ∈ tsupport cutoff, 0 ≤ gradientSize point)
    (hgrowth : ∀ point ∈ tsupport cutoff,
      |source point| ≤ driftBound * gradientSize point + forcingBound) :
    Integrable (fun point => cutoff point ^ 2 * source point ^ 2) ∧
      (∫ point, cutoff point ^ 2 * source point ^ 2) ≤
        2 * driftBound ^ 2 * (∫ point, cutoff point ^ 2 * gradientSize point ^ 2) +
          2 * forcingBound ^ 2 * (∫ point, cutoff point ^ 2) := by
  have hsupportProduct (function : SpatialPoint → ℝ) :
      Function.support (fun point => cutoff point ^ 2 * function point ^ 2) ⊆ tsupport cutoff := by
    intro point hpoint
    by_contra houtside
    exact hpoint (by simp only [image_eq_zero_of_notMem_tsupport houtside, zero_pow two_ne_zero, zero_mul])
  have hsourceIntegrable := integrable_of_tsupport_subset_compact _ _ hsupport
    ((hcutoff.pow 2).continuousOn.mul (hsource.pow 2)) (hsupportProduct source)
  have hgradientIntegrable := integrable_of_tsupport_subset_compact _ _ hsupport
    ((hcutoff.pow 2).continuousOn.mul (hgradient.pow 2)) (hsupportProduct gradientSize)
  have hcutoffIntegrable := integrable_of_tsupport_subset_compact
    (fun point => cutoff point ^ 2) (tsupport cutoff) hsupport (hcutoff.pow 2).continuousOn (by
      intro point hpoint
      by_contra houtside
      exact hpoint (by simp only [image_eq_zero_of_notMem_tsupport houtside, zero_pow two_ne_zero]))
  refine ⟨hsourceIntegrable, ?_⟩
  have hpointwise (point : SpatialPoint) : cutoff point ^ 2 * source point ^ 2 ≤
      2 * driftBound ^ 2 * (cutoff point ^ 2 * gradientSize point ^ 2) +
        2 * forcingBound ^ 2 * cutoff point ^ 2 := by
    by_cases hpoint : point ∈ tsupport cutoff
    · have h := mul_le_mul_of_nonneg_left
        (source_square_le_of_linear_growth (source point) (gradientSize point) driftBound forcingBound
          (hgradientNonnegative point hpoint) hdrift hforcing (hgrowth point hpoint)) (sq_nonneg (cutoff point))
      convert h using 1
      ring
    · simp only [image_eq_zero_of_notMem_tsupport hpoint, zero_pow two_ne_zero,
        zero_mul, mul_zero, zero_add, le_refl]
  have hintegral := integral_mono hsourceIntegrable
    ((hgradientIntegrable.const_mul (2 * driftBound ^ 2)).add
      (hcutoffIntegrable.const_mul (2 * forcingBound ^ 2))) hpointwise
  rw [integral_add' (hgradientIntegrable.const_mul _) (hcutoffIntegrable.const_mul _)] at hintegral
  simpa only [Pi.pow_apply, Pi.mul_apply, integral_const_mul] using hintegral

theorem lp_norm_sq_eq_integral_sq {X : Type*} [MeasurableSpace X]
    {measure : Measure X} {function : X → ℝ} (hfunction : MemLp function 2 measure) :
    ‖hfunction.toLp function‖ ^ 2 = ∫ point, function point ^ 2 ∂measure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hfunction.coeFn_toLp] with point hpoint
  simp only [hpoint, Real.inner_apply, pow_two]

theorem source_L2_restrict_of_cutoff_one
    (source cutoff : SpatialPoint → ℝ) (region : Set SpatialPoint)
    (hregion : MeasurableSet region) (hsource : ContinuousOn source region)
    (hcutoff : ∀ point ∈ region, cutoff point = 1)
    (hintegrable : Integrable (fun point => cutoff point ^ 2 * source point ^ 2))
    (constant : ℝ) (hbound : (∫ point, cutoff point ^ 2 * source point ^ 2) ≤ constant) :
    ∃ hsourceL2 : MemLp source 2 (volume.restrict region),
      ‖hsourceL2.toLp source‖ ^ 2 ≤ constant := by
  have hequal : (fun point => cutoff point ^ 2 * source point ^ 2) =ᵐ[volume.restrict region]
      (fun point => source point ^ 2) := by
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    simp only [hcutoff point hpoint, one_pow, one_mul]
  have hsquare : Integrable (fun point => source point ^ 2) (volume.restrict region) :=
    hintegrable.restrict.congr hequal
  have hsourceL2 : MemLp source 2 (volume.restrict region) :=
    (memLp_two_iff_integrable_sq (hsource.aestronglyMeasurable hregion)).mpr hsquare
  refine ⟨hsourceL2, ?_⟩
  rw [lp_norm_sq_eq_integral_sq hsourceL2]
  calc
    _ = ∫ point in region, cutoff point ^ 2 * source point ^ 2 :=
      (integral_congr_ae hequal).symm
    _ ≤ ∫ point, cutoff point ^ 2 * source point ^ 2 :=
      setIntegral_le_integral hintegrable (Eventually.of_forall fun point =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ ≤ constant := hbound

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def scaledCoordinateSource (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function drift regularizer forcing : M → ℝ) (scale : ℝ) (point : SpatialPoint) : ℝ :=
  Real.sqrt ((coordinateChart.metricInCoordinates data point).det) *
    data.regularizedLaplacianSource function drift (fun other => scale * regularizer other)
      (fun other => scale * forcing other) (coordinateChart.chart.symm point)

theorem scaledCoordinateSource_continuousOn
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function drift regularizer forcing : M → ℝ) (scale : ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (region : Set SpatialPoint) (htarget : region ⊆ coordinateChart.chart.target)
    (hfunction : ∀ point ∈ region,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (coordinateChart.chart.symm point)) :
    ContinuousOn (coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale) region := by
  intro point hpoint
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgradient := data.gradient_contMDiffAt_one (hfunction point hpoint)
  have hnorm : ContinuousAt (fun other => data.tangentNorm other (data.gradient function other))
      (coordinateChart.chart.symm point) := by
    have hsquare := (hgradient.inner_bundle hgradient).continuousAt.sqrt
    change ContinuousAt (fun other => Real.sqrt (data.metric.inner other
      (data.gradient function other) (data.gradient function other))) _
    convert hsquare using 1
    funext other
    rfl
  have hregularizerAt : ContinuousAt (fun other => scale * regularizer other)
      (coordinateChart.chart.symm point) := (continuous_const.mul hregularizer).continuousAt
  have hforcingAt : ContinuousAt (fun other => scale * forcing other)
      (coordinateChart.chart.symm point) := (continuous_const.mul hforcing).continuousAt
  have hsourceAt : ContinuousAt
      (data.regularizedLaplacianSource function drift
        (fun other => scale * regularizer other) (fun other => scale * forcing other))
      (coordinateChart.chart.symm point) :=
    (hdrift.continuousAt.mul ((hnorm.pow 2).add (hregularizerAt.pow 2)).sqrt).add hforcingAt
  have hsourceCoordinate := hsourceAt.comp_of_eq
    ((coordinateChart.chart.symm.continuousOn point (htarget hpoint)).continuousAt
      (coordinateChart.chart.open_target.mem_nhds (htarget hpoint))) rfl
  have hmetric := coordinateChart.metricInCoordinates_contDiffAt data (htarget hpoint)
  have hdensity := ((contDiffAt_tensor_det (fun i j =>
    (tensorEntryMap i j).contDiff.contDiffAt.comp point hmetric)).sqrt
      (coordinateChart.metricInCoordinates_posDef data (htarget hpoint)).det_pos.ne').continuousAt
  exact (hdensity.mul hsourceCoordinate).continuousWithinAt

theorem exists_uniform_scaledCoordinateSource_growth
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (drift regularizer forcing : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (compact : Set SpatialPoint) (hcompact : IsCompact compact)
    (htarget : compact ⊆ coordinateChart.chart.target) :
    ∃ driftBound ≥ (0 : ℝ), ∃ forcingBound ≥ (0 : ℝ),
      ∀ function : M → ℝ, ∀ scale : ℝ, |scale| ≤ 1 → ∀ point ∈ compact,
      MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (coordinateChart.chart.symm point) →
        |coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale point| ≤
          driftBound * ‖gradient (function ∘ coordinateChart.chart.symm) point‖ + forcingBound := by
  let metric := coordinateChart.metricInCoordinates data
  have hmetric : ∀ point ∈ compact, ContDiffAt ℝ ∞ metric point :=
    fun point hpoint => coordinateChart.metricInCoordinates_contDiffAt data (htarget hpoint)
  have hinverse : ContinuousOn (fun point => (metric point)⁻¹) compact := by
    intro point hpoint
    exact (contDiffAt_tensor_inverse (hmetric point hpoint)
      (coordinateChart.metricInCoordinates_posDef data (htarget hpoint)).det_pos.ne').continuousAt.continuousWithinAt
  have hmatrix : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hprincipal : ContinuousOn (coordinatePrincipal metric) compact := hmatrix.comp_continuousOn hinverse
  have hdensity : ContinuousOn (fun point => Real.sqrt (metric point).det) compact := by
    intro point hpoint
    exact ((contDiffAt_tensor_det (fun i j =>
      (tensorEntryMap i j).contDiff.contDiffAt.comp point (hmetric point hpoint))).sqrt
        (coordinateChart.metricInCoordinates_posDef data (htarget hpoint)).det_pos.ne').continuousAt.continuousWithinAt
  have hdriftCoordinate : ContinuousOn (drift ∘ coordinateChart.chart.symm) compact :=
    (hdrift.comp_continuousOn coordinateChart.chart.symm.continuousOn).mono htarget
  have hregularizerCoordinate : ContinuousOn (regularizer ∘ coordinateChart.chart.symm) compact :=
    (hregularizer.comp_continuousOn coordinateChart.chart.symm.continuousOn).mono htarget
  have hforcingCoordinate : ContinuousOn (forcing ∘ coordinateChart.chart.symm) compact :=
    (hforcing.comp_continuousOn coordinateChart.chart.symm.continuousOn).mono htarget
  let driftWeight := fun point => |Real.sqrt (metric point).det * drift (coordinateChart.chart.symm point)| *
    Real.sqrt ‖coordinatePrincipal metric point‖
  let forcingWeight := fun point => |Real.sqrt (metric point).det| *
    (|drift (coordinateChart.chart.symm point)| * |regularizer (coordinateChart.chart.symm point)| +
      |forcing (coordinateChart.chart.symm point)|)
  have hdriftWeight : ContinuousOn driftWeight compact :=
    (hdensity.mul hdriftCoordinate).abs.mul hprincipal.norm.sqrt
  have hforcingWeight : ContinuousOn forcingWeight compact :=
    hdensity.abs.mul ((hdriftCoordinate.abs.mul hregularizerCoordinate.abs).add hforcingCoordinate.abs)
  obtain ⟨driftBound, hdriftBound⟩ := hcompact.exists_bound_of_continuousOn hdriftWeight
  obtain ⟨forcingBound, hforcingBound⟩ := hcompact.exists_bound_of_continuousOn hforcingWeight
  let B := max 0 driftBound
  let F := max 0 forcingBound
  have hB : 0 ≤ B := le_max_left _ _
  have hF : 0 ≤ F := le_max_left _ _
  refine ⟨B, hB, F, hF, ?_⟩
  intro function scale hscale point hpoint hfunction
  have hBbound : driftWeight point ≤ B := by
    have hnorm : |driftWeight point| ≤ driftBound := by
      simpa only [Real.norm_eq_abs] using hdriftBound point hpoint
    exact (le_abs_self _).trans (hnorm.trans (le_max_right _ _))
  have hFbound : forcingWeight point ≤ F := by
    have hnorm : |forcingWeight point| ≤ forcingBound := by
      simpa only [Real.norm_eq_abs] using hforcingBound point hpoint
    exact (le_abs_self _).trans (hnorm.trans (le_max_right _ _))
  have hgrowth := coordinateChart.regularized_source_coordinate_growth_at data function drift
    (fun other => scale * regularizer other) (fun other => scale * forcing other) (htarget hpoint) hfunction
  have hscaledWeight : |Real.sqrt (metric point).det| *
      (|drift (coordinateChart.chart.symm point)| * |scale * regularizer (coordinateChart.chart.symm point)| +
        |scale * forcing (coordinateChart.chart.symm point)|) ≤ F := by
    calc
      _ = |scale| * forcingWeight point := by simp only [forcingWeight, abs_mul]; ring
      _ ≤ 1 * forcingWeight point :=
        mul_le_mul_of_nonneg_right hscale (by dsimp only [forcingWeight]; positivity)
      _ ≤ F := by simpa only [one_mul] using hFbound
  exact hgrowth.trans (add_le_add
    (by
      change driftWeight point * ‖gradient (function ∘ coordinateChart.chart.symm) point‖ ≤ _
      exact mul_le_mul_of_nonneg_right hBbound (norm_nonneg _)) hscaledWeight)

theorem exists_uniform_cutoff_source_L2_bound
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
        (coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale point) ^ 2) ∧
      (∫ point, cutoff point ^ 2 *
        (coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale point) ^ 2) ≤
          constant * (1 + bound ^ 2) := by
  obtain ⟨gradientConstant, hgradientConstant, hgradientEstimate⟩ :=
    coordinateChart.exists_uniform_cutoff_gradient_L2_bound data drift regularizer forcing hdrift
      hregularizer hforcing cutoff hcutoff hsupport hnonempty htarget
  obtain ⟨B, hB, F, hF, hgrowth⟩ := coordinateChart.exists_uniform_scaledCoordinateSource_growth
    data drift regularizer forcing hdrift hregularizer hforcing (tsupport cutoff) hsupport htarget
  let cutoffMass := ∫ point, cutoff point ^ 2
  have hcutoffMass : 0 ≤ cutoffMass := integral_nonneg fun point => sq_nonneg _
  let constant := 2 * B ^ 2 * gradientConstant + 2 * F ^ 2 * cutoffMass
  have hconstant : 0 ≤ constant := add_nonneg
    (mul_nonneg (by positivity) hgradientConstant) (mul_nonneg (by positivity) hcutoffMass)
  refine ⟨constant, hconstant, ?_⟩
  intro function scale bound hbound hscale hfunction hequation hfunctionBound
  let coordinate := function ∘ coordinateChart.chart.symm
  let source := coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale
  have hsource := coordinateChart.scaledCoordinateSource_continuousOn data function drift regularizer forcing
    scale hdrift hregularizer hforcing (tsupport cutoff) htarget hfunction
  have hgradient : ContinuousOn (fun point => ‖gradient coordinate point‖) (tsupport cutoff) := by
    intro point hpoint
    have hregular := coordinateChart.scalar_contDiffAt_of_contMDiffAt_two function (htarget hpoint)
      (hfunction point hpoint)
    have hgradientAt : ContinuousAt (gradient coordinate) point := by
      change ContinuousAt
        (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ coordinate other)) point
      exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuousAt.comp
        (hregular.continuousAt_fderiv (by norm_num))
    exact hgradientAt.norm.continuousWithinAt
  obtain ⟨hintegrable, hsourceEstimate⟩ := weighted_source_square_integral_le source
    (fun point => ‖gradient coordinate point‖) cutoff hcutoff.continuous hsupport hsource hgradient B F hB hF
    (fun point _ => norm_nonneg _) (fun point hpoint => hgrowth function scale hscale point hpoint
      ((hfunction point hpoint).mdifferentiableAt (by norm_num)))
  obtain ⟨_, hgradientBound⟩ := hgradientEstimate function scale bound hbound hscale hfunction hequation hfunctionBound
  refine ⟨hintegrable, ?_⟩
  have hlarge : 1 ≤ 1 + bound ^ 2 := by nlinarith only [sq_nonneg bound]
  have hforcingBound : 2 * F ^ 2 * cutoffMass ≤
      2 * F ^ 2 * cutoffMass * (1 + bound ^ 2) := by
    have hforcingNonnegative : 0 ≤ 2 * F ^ 2 * cutoffMass :=
      mul_nonneg (by positivity) hcutoffMass
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlarge hforcingNonnegative
  calc
    _ ≤ 2 * B ^ 2 * (∫ point, cutoff point ^ 2 * ‖gradient coordinate point‖ ^ 2) +
        2 * F ^ 2 * cutoffMass := hsourceEstimate
    _ ≤ 2 * B ^ 2 * (gradientConstant * (1 + bound ^ 2)) +
        2 * F ^ 2 * cutoffMass * (1 + bound ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hgradientBound (by positivity))
        hforcingBound
    _ = constant * (1 + bound ^ 2) := by dsimp only [constant]; ring

theorem exists_uniform_source_L2_on_cutoff_one
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (drift regularizer forcing : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (cutoff : SpatialPoint → ℝ) (hcutoff : ContDiff ℝ 2 cutoff)
    (hsupport : HasCompactSupport cutoff) (hnonempty : (tsupport cutoff).Nonempty)
    (htarget : tsupport cutoff ⊆ coordinateChart.chart.target)
    (region : Set SpatialPoint) (hregion : MeasurableSet region)
    (hregionCutoff : ∀ point ∈ region, cutoff point = 1) :
    ∃ constant ≥ (0 : ℝ), ∀ function : M → ℝ, ∀ scale bound : ℝ,
      0 ≤ bound → |scale| ≤ 1 →
      (∀ point ∈ tsupport cutoff,
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (coordinateChart.chart.symm point)) →
      (∀ point ∈ tsupport cutoff,
        -data.laplacian function (coordinateChart.chart.symm point) =
          data.regularizedLaplacianSource function drift (fun other => scale * regularizer other)
            (fun other => scale * forcing other) (coordinateChart.chart.symm point)) →
      (∀ point ∈ tsupport cutoff, |function (coordinateChart.chart.symm point)| ≤ bound) →
      ∃ hsourceL2 : MemLp (coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale)
          2 (volume.restrict region),
        ‖hsourceL2.toLp (coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale)‖ ^ 2 ≤
          constant * (1 + bound ^ 2) := by
  obtain ⟨constant, hconstant, hestimate⟩ := coordinateChart.exists_uniform_cutoff_source_L2_bound
    data drift regularizer forcing hdrift hregularizer hforcing cutoff hcutoff hsupport hnonempty htarget
  refine ⟨constant, hconstant, ?_⟩
  intro function scale bound hbound hscale hfunction hequation hfunctionBound
  obtain ⟨hintegrable, hintegral⟩ := hestimate function scale bound hbound hscale hfunction hequation hfunctionBound
  have hregionSupport : region ⊆ tsupport cutoff := by
    intro point hpoint
    apply subset_tsupport cutoff
    change cutoff point ≠ 0
    rw [hregionCutoff point hpoint]
    exact one_ne_zero
  have hsource := (coordinateChart.scaledCoordinateSource_continuousOn data function drift regularizer forcing
    scale hdrift hregularizer hforcing (tsupport cutoff) htarget hfunction).mono hregionSupport
  exact source_L2_restrict_of_cutoff_one _ cutoff region hregion hsource hregionCutoff hintegrable _ hintegral

end SmoothCoordinateChart

end

end JSPPenrose
