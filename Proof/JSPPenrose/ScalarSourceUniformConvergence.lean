module

public import JSPPenrose.ScalarSourceL2Bound
public import JSPPenrose.RegularizedSourceLipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
Uniform convergence of the coordinate derivative and of the scalar
normalization parameter gives uniform convergence of the actual
density-weighted source. The Lipschitz constant depends only on the
fixed chart, metric, coefficients, and compact set. The argument also
applies when the limiting normalization parameter is zero.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem scaledCoordinateSource_abs_sub_le_at
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (first second drift regularizer forcing : M → ℝ) (firstScale secondScale : ℝ)
    {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target)
    (hfirst : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) first (coordinateChart.chart.symm point))
    (hsecond : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) second (coordinateChart.chart.symm point)) :
    |coordinateChart.scaledCoordinateSource data first drift regularizer forcing firstScale point -
        coordinateChart.scaledCoordinateSource data second drift regularizer forcing secondScale point| ≤
      (|Real.sqrt (coordinateChart.metricInCoordinates data point).det *
          drift (coordinateChart.chart.symm point)| *
        Real.sqrt ‖coordinatePrincipal (coordinateChart.metricInCoordinates data) point‖) *
          ‖fderiv ℝ (first ∘ coordinateChart.chart.symm) point -
            fderiv ℝ (second ∘ coordinateChart.chart.symm) point‖ +
      (|Real.sqrt (coordinateChart.metricInCoordinates data point).det| *
        (|drift (coordinateChart.chart.symm point)| * |regularizer (coordinateChart.chart.symm point)| +
          |forcing (coordinateChart.chart.symm point)|)) * |firstScale - secondScale| := by
  have hfirstCoordinate : DifferentiableAt ℝ (first ∘ coordinateChart.chart.symm) point :=
    (hfirst.comp point (coordinateChart.chart_differentiable.mdifferentiableAt_symm hpoint)).differentiableAt
  have hsecondCoordinate : DifferentiableAt ℝ (second ∘ coordinateChart.chart.symm) point :=
    (hsecond.comp point (coordinateChart.chart_differentiable.mdifferentiableAt_symm hpoint)).differentiableAt
  have hcoordinateNorm :
      ‖gradient ((fun other => first other - second other) ∘ coordinateChart.chart.symm) point‖ =
        ‖fderiv ℝ (first ∘ coordinateChart.chart.symm) point -
          fderiv ℝ (second ∘ coordinateChart.chart.symm) point‖ := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    change ‖fderiv ℝ (fun other => (first ∘ coordinateChart.chart.symm) other -
        (second ∘ coordinateChart.chart.symm) other) point‖ = _
    rw [fderiv_fun_sub hfirstCoordinate hsecondCoordinate]
  have hgradient : data.tangentNorm (coordinateChart.chart.symm point)
      (data.gradient first (coordinateChart.chart.symm point) -
        data.gradient second (coordinateChart.chart.symm point)) ≤
      Real.sqrt ‖coordinatePrincipal (coordinateChart.metricInCoordinates data) point‖ *
        ‖fderiv ℝ (first ∘ coordinateChart.chart.symm) point -
          fderiv ℝ (second ∘ coordinateChart.chart.symm) point‖ := by
    rw [← data.gradient_sub_at first second (coordinateChart.chart.symm point) hfirst hsecond,
      ← hcoordinateNorm]
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [coordinateChart.gradientNorm_sq_eq_coordinate_inner_at data
      (fun other => first other - second other) hpoint (hfirst.sub hsecond),
      mul_pow, Real.sq_sqrt (norm_nonneg _)]
    exact (real_inner_le_norm _ _).trans (by
      simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right
        ((coordinatePrincipal (coordinateChart.metricInCoordinates data) point).le_opNorm
          (gradient ((fun other => first other - second other) ∘ coordinateChart.chart.symm) point))
        (norm_nonneg _))
  have hregularizer :
      |firstScale * regularizer (coordinateChart.chart.symm point) -
        secondScale * regularizer (coordinateChart.chart.symm point)| =
      |firstScale - secondScale| * |regularizer (coordinateChart.chart.symm point)| := by
    rw [← sub_mul, abs_mul]
  have hforcing :
      |firstScale * forcing (coordinateChart.chart.symm point) -
        secondScale * forcing (coordinateChart.chart.symm point)| =
      |firstScale - secondScale| * |forcing (coordinateChart.chart.symm point)| := by
    rw [← sub_mul, abs_mul]
  have hsource := data.regularizedLaplacianSource_abs_sub_le first second drift
    (fun other => firstScale * regularizer other) (fun other => secondScale * regularizer other)
    (fun other => firstScale * forcing other) (fun other => secondScale * forcing other)
    (coordinateChart.chart.symm point)
  rw [hregularizer, hforcing] at hsource
  have hsourceBound := hsource.trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hgradient le_rfl) (abs_nonneg _)) le_rfl)
  simp only [scaledCoordinateSource]
  rw [← mul_sub, abs_mul]
  calc
    _ ≤ |Real.sqrt (coordinateChart.metricInCoordinates data point).det| *
        (|drift (coordinateChart.chart.symm point)| *
          (Real.sqrt ‖coordinatePrincipal (coordinateChart.metricInCoordinates data) point‖ *
            ‖fderiv ℝ (first ∘ coordinateChart.chart.symm) point -
              fderiv ℝ (second ∘ coordinateChart.chart.symm) point‖ +
            |firstScale - secondScale| * |regularizer (coordinateChart.chart.symm point)|) +
          |firstScale - secondScale| * |forcing (coordinateChart.chart.symm point)|) :=
      mul_le_mul_of_nonneg_left hsourceBound (abs_nonneg _)
    _ = _ := by rw [abs_mul]; ring

theorem exists_uniform_scaledCoordinateSource_difference_bound
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (drift regularizer forcing : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (compact : Set SpatialPoint) (hcompact : IsCompact compact)
    (htarget : compact ⊆ coordinateChart.chart.target) :
    ∃ constant ≥ (0 : ℝ), ∀ first second : M → ℝ, ∀ firstScale secondScale : ℝ,
      ∀ point ∈ compact,
        MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) first (coordinateChart.chart.symm point) →
        MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) second (coordinateChart.chart.symm point) →
        |coordinateChart.scaledCoordinateSource data first drift regularizer forcing firstScale point -
            coordinateChart.scaledCoordinateSource data second drift regularizer forcing secondScale point| ≤
          constant * (‖fderiv ℝ (first ∘ coordinateChart.chart.symm) point -
            fderiv ℝ (second ∘ coordinateChart.chart.symm) point‖ + |firstScale - secondScale|) := by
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
  let scaleWeight := fun point => |Real.sqrt (metric point).det| *
    (|drift (coordinateChart.chart.symm point)| * |regularizer (coordinateChart.chart.symm point)| +
      |forcing (coordinateChart.chart.symm point)|)
  have hdriftWeight : ContinuousOn driftWeight compact :=
    (hdensity.mul hdriftCoordinate).abs.mul hprincipal.norm.sqrt
  have hscaleWeight : ContinuousOn scaleWeight compact :=
    hdensity.abs.mul ((hdriftCoordinate.abs.mul hregularizerCoordinate.abs).add hforcingCoordinate.abs)
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn (hdriftWeight.add hscaleWeight)
  let constant := max 0 bound
  refine ⟨constant, le_max_left _ _, ?_⟩
  intro first second firstScale secondScale point hpoint hfirst hsecond
  have hdriftNonnegative : 0 ≤ driftWeight point :=
    mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hscaleNonnegative : 0 ≤ scaleWeight point :=
    mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
  have hweightBound : driftWeight point + scaleWeight point ≤ constant := by
    have hnorm : |driftWeight point + scaleWeight point| ≤ bound := by
      simpa only [Pi.add_apply, Real.norm_eq_abs] using hbound point hpoint
    exact (le_abs_self _).trans (hnorm.trans (le_max_right _ _))
  have hdriftBound : driftWeight point ≤ constant :=
    (le_add_of_nonneg_right hscaleNonnegative).trans hweightBound
  have hscaleBound : scaleWeight point ≤ constant :=
    (le_add_of_nonneg_left hdriftNonnegative).trans hweightBound
  calc
    _ ≤ driftWeight point *
        ‖fderiv ℝ (first ∘ coordinateChart.chart.symm) point -
          fderiv ℝ (second ∘ coordinateChart.chart.symm) point‖ +
        scaleWeight point * |firstScale - secondScale| :=
      coordinateChart.scaledCoordinateSource_abs_sub_le_at data first second drift regularizer forcing
        firstScale secondScale (htarget hpoint) hfirst hsecond
    _ ≤ constant *
        ‖fderiv ℝ (first ∘ coordinateChart.chart.symm) point -
          fderiv ℝ (second ∘ coordinateChart.chart.symm) point‖ +
        constant * |firstScale - secondScale| :=
      add_le_add (mul_le_mul_of_nonneg_right hdriftBound (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hscaleBound (abs_nonneg _))
    _ = _ := (mul_add _ _ _).symm

theorem scaledCoordinateSource_tendstoUniformlyOn_of_fderiv
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (drift regularizer forcing : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (compact : Set SpatialPoint) (hcompact : IsCompact compact)
    (htarget : compact ⊆ coordinateChart.chart.target)
    {ι : Type*} {filter : Filter ι} (sequence : ι → M → ℝ) (limit : M → ℝ)
    (scales : ι → ℝ) (limitScale : ℝ)
    (hsequence : ∀ᶠ index in filter, ∀ point ∈ compact,
      MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (sequence index) (coordinateChart.chart.symm point))
    (hlimit : ∀ point ∈ compact,
      MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) limit (coordinateChart.chart.symm point))
    (hderivatives : TendstoUniformlyOn
      (fun index point => fderiv ℝ (sequence index ∘ coordinateChart.chart.symm) point)
      (fun point => fderiv ℝ (limit ∘ coordinateChart.chart.symm) point) filter compact)
    (hscales : Tendsto scales filter (𝓝 limitScale)) :
    TendstoUniformlyOn
      (fun index => coordinateChart.scaledCoordinateSource data (sequence index) drift regularizer forcing (scales index))
      (coordinateChart.scaledCoordinateSource data limit drift regularizer forcing limitScale) filter compact := by
  obtain ⟨constant, hconstant, hbound⟩ :=
    coordinateChart.exists_uniform_scaledCoordinateSource_difference_bound data drift regularizer forcing
      hdrift hregularizer hforcing compact hcompact htarget
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  let delta := epsilon / (2 * (constant + 1))
  have hconstantPositive : 0 < constant + 1 := by linarith
  have hdenominatorPositive : 0 < 2 * (constant + 1) :=
    mul_pos (by norm_num) hconstantPositive
  have hdelta : 0 < delta := div_pos hepsilon hdenominatorPositive
  have hderivativeClose := Metric.tendstoUniformlyOn_iff.mp hderivatives delta hdelta
  have hscaleClose := Metric.tendsto_nhds.mp hscales delta hdelta
  filter_upwards [hsequence, hderivativeClose, hscaleClose] with index hindex hderivative hscale
  intro point hpoint
  have hderivativeNorm :
      ‖fderiv ℝ (sequence index ∘ coordinateChart.chart.symm) point -
        fderiv ℝ (limit ∘ coordinateChart.chart.symm) point‖ < delta := by
    have h := hderivative point hpoint
    rwa [dist_comm, dist_eq_norm] at h
  have hscaleAbs : |scales index - limitScale| < delta := by
    simpa only [Real.dist_eq] using hscale
  have hsum :
      ‖fderiv ℝ (sequence index ∘ coordinateChart.chart.symm) point -
        fderiv ℝ (limit ∘ coordinateChart.chart.symm) point‖ + |scales index - limitScale| <
      delta + delta := add_lt_add hderivativeNorm hscaleAbs
  calc
    _ = |coordinateChart.scaledCoordinateSource data (sequence index) drift regularizer forcing (scales index) point -
        coordinateChart.scaledCoordinateSource data limit drift regularizer forcing limitScale point| := by
      rw [dist_comm, Real.dist_eq]
    _ ≤ constant *
        (‖fderiv ℝ (sequence index ∘ coordinateChart.chart.symm) point -
          fderiv ℝ (limit ∘ coordinateChart.chart.symm) point‖ + |scales index - limitScale|) :=
      hbound (sequence index) limit (scales index) limitScale point hpoint (hindex point hpoint) (hlimit point hpoint)
    _ ≤ (constant + 1) *
        (‖fderiv ℝ (sequence index ∘ coordinateChart.chart.symm) point -
          fderiv ℝ (limit ∘ coordinateChart.chart.symm) point‖ + |scales index - limitScale|) :=
      mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (norm_nonneg _) (abs_nonneg _))
    _ < (constant + 1) * (delta + delta) := mul_lt_mul_of_pos_left hsum hconstantPositive
    _ = epsilon / (2 * (constant + 1)) * (2 * (constant + 1)) := by
      dsimp only [delta]
      ring
    _ = epsilon := div_mul_cancel₀ _ hdenominatorPositive.ne'

theorem scaledCoordinateSource_zero
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function drift regularizer forcing : M → ℝ) (point : SpatialPoint) :
    coordinateChart.scaledCoordinateSource data function drift regularizer forcing 0 point =
      Real.sqrt (coordinateChart.metricInCoordinates data point).det *
        drift (coordinateChart.chart.symm point) *
          data.tangentNorm (coordinateChart.chart.symm point)
            (data.gradient function (coordinateChart.chart.symm point)) := by
  simp only [scaledCoordinateSource, SmoothInitialData.regularizedLaplacianSource,
    SmoothInitialData.regularizedGradientNorm, zero_mul, zero_pow two_ne_zero, add_zero,
    Real.sqrt_sq (data.tangentNorm_nonneg _ _), mul_assoc]

theorem scaledCoordinateSource_tendstoUniformlyOn_zero_of_fderiv
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (drift regularizer forcing : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (compact : Set SpatialPoint) (hcompact : IsCompact compact)
    (htarget : compact ⊆ coordinateChart.chart.target)
    {ι : Type*} {filter : Filter ι} (sequence : ι → M → ℝ) (limit : M → ℝ) (scales : ι → ℝ)
    (hsequence : ∀ᶠ index in filter, ∀ point ∈ compact,
      MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (sequence index) (coordinateChart.chart.symm point))
    (hlimit : ∀ point ∈ compact,
      MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) limit (coordinateChart.chart.symm point))
    (hderivatives : TendstoUniformlyOn
      (fun index point => fderiv ℝ (sequence index ∘ coordinateChart.chart.symm) point)
      (fun point => fderiv ℝ (limit ∘ coordinateChart.chart.symm) point) filter compact)
    (hscales : Tendsto scales filter (𝓝 0)) :
    TendstoUniformlyOn
      (fun index => coordinateChart.scaledCoordinateSource data (sequence index) drift regularizer forcing (scales index))
      (fun point => Real.sqrt (coordinateChart.metricInCoordinates data point).det *
        drift (coordinateChart.chart.symm point) *
          data.tangentNorm (coordinateChart.chart.symm point)
            (data.gradient limit (coordinateChart.chart.symm point))) filter compact := by
  apply (coordinateChart.scaledCoordinateSource_tendstoUniformlyOn_of_fderiv data drift regularizer forcing
    hdrift hregularizer hforcing compact hcompact htarget sequence limit scales 0
    hsequence hlimit hderivatives hscales).congr_right
  intro point _
  exact coordinateChart.scaledCoordinateSource_zero data limit drift regularizer forcing point

end SmoothCoordinateChart

end

end JSPPenrose
