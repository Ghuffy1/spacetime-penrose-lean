module

public import JSPPenrose.HalfSpaceScalarEnergy
public import JSPPenrose.EvenExtensionH1

/-!
Uniform coercivity and source growth in the actual sheared boundary chart.
The homogeneous unknown is allowed a fixed scaled Neumann lift in the
regularized source. All constants are chosen before that unknown and scale.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Bundle Filter Manifold Matrix MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose

theorem exists_weighted_principal_bounds_of_continuousOn
    (metric : TensorField) (compact : Set SpatialPoint) (hcompact : IsCompact compact)
    (hnonempty : compact.Nonempty) (hmetric : ContinuousOn metric compact)
    (hpositive : ∀ point ∈ compact, (metric point).PosDef) :
    ∃ ellipticity > (0 : ℝ), ∃ fluxBound ≥ (0 : ℝ),
      (∀ point ∈ compact, ∀ vector : SpatialPoint,
        ellipticity * ‖vector‖ ^ 2 ≤
          ⟪(Real.sqrt (metric point).det • coordinatePrincipal metric point) vector, vector⟫) ∧
      (∀ point ∈ compact, ‖Real.sqrt (metric point).det • coordinatePrincipal metric point‖ ≤ fluxBound) := by
  have hdet : Continuous (fun matrix : CovariantTensor => matrix.det) :=
    (continuous_id : Continuous (fun matrix : CovariantTensor => matrix)).matrix_det
  have hdensity : ContinuousOn (fun point => Real.sqrt (metric point).det) compact :=
    (hdet.comp_continuousOn hmetric).sqrt
  have hinverse := tensorInverse_continuousOn hmetric (fun point hpoint => (hpositive point hpoint).det_pos.ne')
  have hmatrix : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hcontinuous : ContinuousOn
      (fun point => Real.sqrt (metric point).det • coordinatePrincipal metric point) compact :=
    hdensity.smul (hmatrix.comp_continuousOn hinverse)
  obtain ⟨ellipticity, hellipticity, helliptic⟩ := Elliptic.exists_uniformlyElliptic_on_compact
    (fun point => Real.sqrt (metric point).det • coordinatePrincipal metric point)
    compact hcompact hnonempty hcontinuous
    (by
      intro point hpoint first second
      change inner ℝ ((Real.sqrt (metric point).det • coordinatePrincipal metric point) first) second =
        inner ℝ first ((Real.sqrt (metric point).det • coordinatePrincipal metric point) second)
      rw [smul_apply, real_inner_smul_left, smul_apply, real_inner_smul_right]
      exact congrArg (fun value => Real.sqrt (metric point).det * value)
        (coordinatePrincipal_symmetric (hpositive point hpoint) first second))
    (by
      intro point hpoint vector hvector
      rw [smul_apply, real_inner_smul_left]
      exact mul_pos (Real.sqrt_pos.mpr (hpositive point hpoint).det_pos)
        (coordinatePrincipal_positive (hpositive point hpoint) vector hvector))
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hcontinuous
  exact ⟨ellipticity, hellipticity, max 0 bound, le_max_left _ _, helliptic.coercive,
    fun point hpoint => (hbound point hpoint).trans (le_max_right _ _)⟩

namespace BoundaryPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def liftedShearedSource (center : BoundaryPoint M) (data : SmoothInitialData M)
    (coefficient : SpatialPoint → SpatialPoint) (function drift regularizer forcing lift : M → ℝ)
    (scale : ℝ) (point : SpatialPoint) : ℝ :=
  Real.sqrt (BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data) point).det *
    (data.regularizedLaplacianSource (fun other => function other + scale * lift other)
      drift (fun other => scale * regularizer other) (fun other => scale * forcing other)
      (shearParametrization center coefficient point) +
      scale * data.laplacian lift (shearParametrization center coefficient point))

theorem shearParametrization_continuousWithinAt
    (center : BoundaryPoint M) (coefficient : SpatialPoint → SpatialPoint)
    (hnormal : ∀ point, coefficient point 0 = 0) {point : SpatialPoint}
    (hcoefficient : ContDiffAt ℝ ∞ coefficient point)
    (htarget : BoundaryShear.shearMap 0 coefficient point ∈ (extChartAt (𝓡∂ 3) center.val).target) :
    ContinuousWithinAt (shearParametrization center coefficient) (range (𝓡∂ 3)) point := by
  have hinverse : ContMDiffWithinAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) 2
      (extChartAt (𝓡∂ 3) center.val).symm (range (𝓡∂ 3))
      (BoundaryShear.shearMap 0 coefficient point) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := 2) center.val _ htarget).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin_of_mem htarget)
  exact hinverse.continuousWithinAt.comp
    (BoundaryShear.shearMap_contDiffAt 0 hcoefficient).continuousAt.continuousWithinAt
    (shearMap_preserves_halfSpace coefficient hnormal)

theorem exists_sheared_metric_and_lifted_source_bounds
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (coefficient : SpatialPoint → SpatialPoint) (hnormal : ∀ point, coefficient point 0 = 0)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0 coefficient)
    (hforward : ContDiffOn ℝ ∞ change change.source) (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hcoefficient : ContDiffOn ℝ ∞ coefficient change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3)) (extChartAt (𝓡∂ 3) center.val).target)
    (compact : Set SpatialPoint) (hcompact : IsCompact compact) (hnonempty : compact.Nonempty)
    (hsource : compact ⊆ change.source) (hupper : compact ⊆ range (𝓡∂ 3))
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift) :
    let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
    ∃ ellipticity > (0 : ℝ), ∃ fluxBound ≥ (0 : ℝ),
      ∃ driftBound ≥ (0 : ℝ), ∃ forcingBound ≥ (0 : ℝ),
      (∀ point ∈ compact, ∀ vector : SpatialPoint,
        ellipticity * ‖vector‖ ^ 2 ≤
          ⟪(Real.sqrt (metric point).det • coordinatePrincipal metric point) vector, vector⟫) ∧
      (∀ point ∈ compact, ‖Real.sqrt (metric point).det • coordinatePrincipal metric point‖ ≤ fluxBound) ∧
      ∀ (function : M → ℝ) (scale : ℝ), |scale| ≤ 1 → ∀ point ∈ compact, 0 < point 0 →
        MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (shearParametrization center coefficient point) →
        |liftedShearedSource center data coefficient function drift regularizer forcing lift scale point| ≤
          driftBound * ‖gradient (function ∘ shearParametrization center coefficient) point‖ + forcingBound := by
  let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
  let parametrization := shearParametrization center coefficient
  let coordinateChart := (interiorSmoothCoordinateChart center.val).changeCoordinates change hforward hinverse
  have hregular (point : SpatialPoint) (hpoint : point ∈ compact) : ContDiffAt ℝ ∞ coefficient point :=
    (hcoefficient point (hsource hpoint)).contDiffAt (change.open_source.mem_nhds (hsource hpoint))
  have htarget (point : SpatialPoint) (hpoint : point ∈ compact) :
      BoundaryShear.shearMap 0 coefficient point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
    rw [← hformula]
    exact hmaps ⟨hsource hpoint, hupper hpoint⟩
  have hmetricWithin (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ metric (range (𝓡∂ 3)) point :=
    pulledBackBoundaryMetric_contDiffWithinAt center data coefficient hnormal (hregular point hpoint) (htarget point hpoint)
  have hmetric : ContinuousOn metric compact := fun point hpoint =>
    (hmetricWithin point hpoint).continuousWithinAt.mono hupper
  have hpositive (point : SpatialPoint) (hpoint : point ∈ compact) : (metric point).PosDef :=
    pulledBackBoundaryMetric_posDef center data coefficient (htarget point hpoint)
      (BoundaryShear.shearDerivative_injective_of_chart coefficient change hformula hforward hinverse
        (hsource hpoint) ((hregular point hpoint).differentiableAt (by simp)))
  have hparam : ContinuousOn parametrization compact := fun point hpoint =>
    (shearParametrization_continuousWithinAt center coefficient hnormal (hregular point hpoint)
      (htarget point hpoint)).mono hupper
  have hdet : Continuous (fun matrix : CovariantTensor => matrix.det) :=
    (continuous_id : Continuous (fun matrix : CovariantTensor => matrix)).matrix_det
  have hdensity : ContinuousOn (fun point => Real.sqrt (metric point).det) compact :=
    (hdet.comp_continuousOn hmetric).sqrt
  have hinverseMetric := tensorInverse_continuousOn hmetric (fun point hpoint => (hpositive point hpoint).det_pos.ne')
  have hmatrix : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hprincipal : ContinuousOn (coordinatePrincipal metric) compact := hmatrix.comp_continuousOn hinverseMetric
  have hdriftCoordinate := hdrift.comp_continuousOn hparam
  have hregularizerCoordinate := hregularizer.comp_continuousOn hparam
  have hforcingCoordinate := hforcing.comp_continuousOn hparam
  have hliftGradient := (data.gradientNorm_continuous lift hlift).comp_continuousOn hparam
  have hliftLaplacian := ((show ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.laplacian lift) from
    fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point))).continuous).comp_continuousOn hparam
  let driftWeight := fun point => |Real.sqrt (metric point).det * drift (parametrization point)| *
    Real.sqrt ‖coordinatePrincipal metric point‖
  let forcingWeight := fun point => |Real.sqrt (metric point).det| *
    (|drift (parametrization point)| *
      (data.tangentNorm (parametrization point) (data.gradient lift (parametrization point)) +
        |regularizer (parametrization point)|) + |forcing (parametrization point)| +
        |data.laplacian lift (parametrization point)|)
  have hdriftWeight : ContinuousOn driftWeight compact :=
    (hdensity.mul hdriftCoordinate).abs.mul hprincipal.norm.sqrt
  have hforcingWeight : ContinuousOn forcingWeight compact :=
    hdensity.abs.mul (((hdriftCoordinate.abs.mul (hliftGradient.add hregularizerCoordinate.abs)).add
      hforcingCoordinate.abs).add hliftLaplacian.abs)
  obtain ⟨driftBound, hdriftBound⟩ := hcompact.exists_bound_of_continuousOn hdriftWeight
  obtain ⟨forcingBound, hforcingBound⟩ := hcompact.exists_bound_of_continuousOn hforcingWeight
  obtain ⟨ellipticity, hellipticity, fluxBound, hfluxBound, hcoercive, hflux⟩ :=
    exists_weighted_principal_bounds_of_continuousOn metric compact hcompact hnonempty hmetric hpositive
  refine ⟨ellipticity, hellipticity, fluxBound, hfluxBound,
    max 0 driftBound, le_max_left _ _, max 0 forcingBound, le_max_left _ _, hcoercive, hflux, ?_⟩
  intro function scale hscale point hpoint hheight hfunction
  have hpointInterior : point ∈ coordinateChart.chart.target := by
    refine ⟨hsource hpoint, ?_⟩
    apply mem_interior_target center
    · change change point ∈ (extChartAt (𝓡∂ 3) center.val).target
      rw [hformula]
      exact htarget point hpoint
    · rw [interior_range_modelWithCornersEuclideanHalfSpace]
      change 0 < change point 0
      rw [hformula, BoundaryShear.shearMap_normal 0 coefficient hnormal]
      exact hheight
  have hinverseFormula : (coordinateChart.chart.symm : SpatialPoint → M) = parametrization := by
    rw [SmoothCoordinateChart.changeCoordinates_inverse, hformula]
    rfl
  have hmetricFormula : coordinateChart.metricInCoordinates data point = metric point :=
    shearedInterior_metric center data coefficient change hformula hforward hinverse hpointInterior
      ((hregular point hpoint).differentiableAt (by simp))
  have hnormFunction : data.tangentNorm (parametrization point) (data.gradient function (parametrization point)) ≤
      Real.sqrt ‖coordinatePrincipal metric point‖ * ‖gradient (function ∘ parametrization) point‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have heq := coordinateChart.gradientNorm_sq_eq_coordinate_inner_at data function hpointInterior
      (by simpa only [hinverseFormula] using hfunction)
    rw [hinverseFormula] at heq
    change data.tangentNorm (parametrization point) (data.gradient function (parametrization point)) ^ 2 =
      ⟪Elliptic.matrixCLM ((coordinateChart.metricInCoordinates data point)⁻¹)
        (gradient (function ∘ parametrization) point), gradient (function ∘ parametrization) point⟫ at heq
    rw [hmetricFormula] at heq
    rw [heq, mul_pow, Real.sq_sqrt (norm_nonneg _)]
    exact (real_inner_le_norm _ _).trans (by
      simpa only [coordinatePrincipal, pow_two, mul_assoc] using mul_le_mul_of_nonneg_right
        ((coordinatePrincipal metric point).le_opNorm (gradient (function ∘ parametrization) point)) (norm_nonneg _))
  have hshiftedGradient : data.gradient (fun other => function other + scale * lift other) (parametrization point) =
      data.gradient function (parametrization point) + scale • data.gradient lift (parametrization point) := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    have hliftAt : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) lift (parametrization point) :=
      hlift.mdifferentiableAt (by simp)
    have hscaledAt : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
        (fun other : M => scale * lift other) (parametrization point) :=
      mdifferentiableAt_const.mul hliftAt
    unfold SmoothInitialData.gradient
    rw [mvfderiv_fun_add (g := function) (g' := fun other : M => scale * lift other) hfunction hscaledAt,
      mvfderiv_fun_mul (f := fun _ : M => scale) (g := lift) mdifferentiableAt_const hliftAt]
    simp only [mvfderiv_const, smul_zero, add_zero, map_add, map_smul]
    rfl
  have hshiftedNorm : data.tangentNorm (parametrization point)
      (data.gradient (fun other => function other + scale * lift other) (parametrization point)) ≤
      data.tangentNorm (parametrization point) (data.gradient function (parametrization point)) +
        |scale| * data.tangentNorm (parametrization point) (data.gradient lift (parametrization point)) := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    rw [hshiftedGradient, data.tangentNorm_eq_bundle_norm, data.tangentNorm_eq_bundle_norm,
      data.tangentNorm_eq_bundle_norm]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
  have hregularized := data.regularizedGradientNorm_le (fun other => function other + scale * lift other)
    (fun other => scale * regularizer other) (parametrization point)
  have hsource : |data.regularizedLaplacianSource (fun other => function other + scale * lift other)
      drift (fun other => scale * regularizer other) (fun other => scale * forcing other)
      (parametrization point) + scale * data.laplacian lift (parametrization point)| ≤
      |drift (parametrization point)| *
        (Real.sqrt ‖coordinatePrincipal metric point‖ * ‖gradient (function ∘ parametrization) point‖ +
          data.tangentNorm (parametrization point) (data.gradient lift (parametrization point)) +
            |regularizer (parametrization point)|) + |forcing (parametrization point)| +
              |data.laplacian lift (parametrization point)| := by
    have hliftNonnegative := data.tangentNorm_nonneg (parametrization point) (data.gradient lift (parametrization point))
    have hregNorm : data.regularizedGradientNorm (fun other => function other + scale * lift other)
        (fun other => scale * regularizer other) (parametrization point) ≤
        Real.sqrt ‖coordinatePrincipal metric point‖ * ‖gradient (function ∘ parametrization) point‖ +
          data.tangentNorm (parametrization point) (data.gradient lift (parametrization point)) +
            |regularizer (parametrization point)| := by
      have hscaleLift := mul_le_mul_of_nonneg_right hscale hliftNonnegative
      have hscaleRegularizer := mul_le_mul_of_nonneg_right hscale (abs_nonneg (regularizer (parametrization point)))
      simp only [Real.norm_eq_abs, abs_mul, one_mul] at hregularized hscaleLift hscaleRegularizer
      linarith
    have hregularizedNonnegative : 0 ≤ data.regularizedGradientNorm
        (fun other => function other + scale * lift other)
        (fun other => scale * regularizer other) (parametrization point) := Real.sqrt_nonneg _
    unfold SmoothInitialData.regularizedLaplacianSource
    calc
      _ ≤ |drift (parametrization point) * data.regularizedGradientNorm
          (fun other => function other + scale * lift other) (fun other => scale * regularizer other)
          (parametrization point)| + |scale * forcing (parametrization point)| +
            |scale * data.laplacian lift (parametrization point)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg hregularizedNonnegative, abs_mul, abs_mul]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hregNorm (abs_nonneg _))
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hscale (abs_nonneg _)))
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hscale (abs_nonneg _))
  have hB : driftWeight point ≤ max 0 driftBound := by
    calc
      driftWeight point ≤ |driftWeight point| := le_abs_self _
      _ ≤ driftBound := by simpa only [Real.norm_eq_abs] using hdriftBound point hpoint
      _ ≤ max 0 driftBound := le_max_right _ _
  have hF : forcingWeight point ≤ max 0 forcingBound := by
    calc
      forcingWeight point ≤ |forcingWeight point| := le_abs_self _
      _ ≤ forcingBound := by simpa only [Real.norm_eq_abs] using hforcingBound point hpoint
      _ ≤ max 0 forcingBound := le_max_right _ _
  calc
    _ ≤ |Real.sqrt (metric point).det| *
        (|drift (parametrization point)| *
          (Real.sqrt ‖coordinatePrincipal metric point‖ * ‖gradient (function ∘ parametrization) point‖ +
            data.tangentNorm (parametrization point) (data.gradient lift (parametrization point)) +
              |regularizer (parametrization point)|) + |forcing (parametrization point)| +
                |data.laplacian lift (parametrization point)|) := by
      change |Real.sqrt (metric point).det * _| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hsource (abs_nonneg _)
    _ = driftWeight point * ‖gradient (function ∘ parametrization) point‖ + forcingWeight point := by
      dsimp only [driftWeight, forcingWeight]
      rw [abs_mul]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hB (norm_nonneg _)) hF

theorem liftedShearedSource_continuousWithinAt
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (coefficient : SpatialPoint → SpatialPoint) (hnormal : ∀ point, coefficient point 0 = 0)
    (function drift regularizer forcing lift : M → ℝ) (scale : ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    {point : SpatialPoint} (hcoefficient : ContDiffAt ℝ ∞ coefficient point)
    (htarget : BoundaryShear.shearMap 0 coefficient point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (shearParametrization center coefficient point)) :
    ContinuousWithinAt (liftedShearedSource center data coefficient function drift regularizer forcing lift scale)
      (range (𝓡∂ 3)) point := by
  let actual := shearParametrization center coefficient point
  let shifted := fun other => function other + scale * lift other
  have hshifted : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 shifted actual :=
    hfunction.add (contMDiffAt_const.mul ((hlift.contMDiffAt (x := actual)).of_le (by norm_num)))
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgradient := data.gradient_contMDiffAt_one hshifted
  have hnorm : ContinuousAt (fun other => data.tangentNorm other (data.gradient shifted other)) actual := by
    have h := (hgradient.inner_bundle hgradient).continuousAt.sqrt
    convert h using 1
    funext other
    rfl
  have hregularizerAt : ContinuousAt (fun other : M => scale * regularizer other) actual :=
    continuousAt_const.mul hregularizer.continuousAt
  have hforcingAt : ContinuousAt (fun other : M => scale * forcing other) actual :=
    continuousAt_const.mul hforcing.continuousAt
  have hsourceAt : ContinuousAt (fun other => data.regularizedLaplacianSource shifted drift
      (fun x => scale * regularizer x) (fun x => scale * forcing x) other + scale * data.laplacian lift other) actual :=
    ((hdrift.continuousAt.mul ((hnorm.pow 2).add (hregularizerAt.pow 2)).sqrt).add hforcingAt).add
      (continuousAt_const.mul (data.laplacian_smoothAt (hlift.contMDiffAt (x := actual))).continuousAt)
  have hparam := shearParametrization_continuousWithinAt center coefficient hnormal hcoefficient htarget
  have hmetric := pulledBackBoundaryMetric_contDiffWithinAt center data coefficient hnormal hcoefficient htarget
  have hdet : Continuous (fun matrix : CovariantTensor => matrix.det) :=
    (continuous_id : Continuous (fun matrix : CovariantTensor => matrix)).matrix_det
  have hdensity : ContinuousWithinAt
      (fun other => Real.sqrt (BoundaryShear.pulledBackMetric 0 coefficient
        (metricInBoundaryCoordinates center data) other).det) (range (𝓡∂ 3)) point :=
    (hdet.continuousAt.comp_continuousWithinAt hmetric.continuousWithinAt).sqrt
  have hsourceCoordinate : ContinuousWithinAt
      (fun coordinate => data.regularizedLaplacianSource shifted drift
        (fun x => scale * regularizer x) (fun x => scale * forcing x)
        (shearParametrization center coefficient coordinate) +
        scale * data.laplacian lift (shearParametrization center coefficient coordinate))
      (range (𝓡∂ 3)) point :=
    hsourceAt.comp_continuousWithinAt (f := shearParametrization center coefficient) hparam
  exact hdensity.mul hsourceCoordinate

theorem sheared_scalar_flux_properties
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0 (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hforward : ContDiffOn ℝ ∞ change change.source) (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hcoefficient : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3)) (extChartAt (𝓡∂ 3) center.val).target)
    (function : M → ℝ) (cutoff : SpatialPoint → ℝ)
    (hsource : ∀ point ∈ tsupport cutoff, 0 ≤ point 0 → point ∈ change.source)
    (hfunction : ∀ point ∈ tsupport cutoff, 0 ≤ point 0 → ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function
      (shearParametrization center (BoundaryShear.boundaryCoefficient 0
        (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))
    (hneumann : ∀ point : BoundaryPoint M, point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source →
      (extChartAt (𝓡∂ 3) center.val) point.val ∈ tsupport cutoff →
        mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = 0) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
    let scalar := function ∘ shearParametrization center coefficient
    let flux := laplacianFluxVectorWithin metric (range (𝓡∂ 3)) scalar
    (∀ point ∈ tsupport cutoff, 0 ≤ point 0 → ContDiffWithinAt ℝ 2 scalar (range (𝓡∂ 3)) point) ∧
    (∀ point ∈ tsupport cutoff, 0 ≤ point 0 → ContDiffWithinAt ℝ 1 flux (range (𝓡∂ 3)) point) ∧
    (∀ point ∈ tsupport cutoff, point 0 = 0 → flux point 0 = 0) ∧
    (∀ point ∈ tsupport cutoff, 0 < point 0 → spatialDivergence flux point =
      Real.sqrt (metric point).det * data.laplacian function (shearParametrization center coefficient point)) ∧
    (∀ point ∈ tsupport cutoff, 0 < point 0 → WithLp.toLp 2 (flux point) =
      (Real.sqrt (metric point).det • coordinatePrincipal metric point) (gradient scalar point)) := by
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
  let scalar := function ∘ shearParametrization center coefficient
  let flux := laplacianFluxVectorWithin metric (range (𝓡∂ 3)) scalar
  have hregular (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff) (hnonnegative : 0 ≤ point 0) :
      ContDiffAt ℝ ∞ coefficient point :=
    (hcoefficient point (hsource point hpoint hnonnegative)).contDiffAt
      (change.open_source.mem_nhds (hsource point hpoint hnonnegative))
  have htarget (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff) (hnonnegative : 0 ≤ point 0) :
      BoundaryShear.shearMap 0 coefficient point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
    rw [← hformula]
    apply hmaps
    refine ⟨hsource point hpoint hnonnegative, ?_⟩
    rwa [range_modelWithCornersEuclideanHalfSpace]
  have hmetric (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff) (hnonnegative : 0 ≤ point 0) :
      ContDiffWithinAt ℝ ∞ metric (range (𝓡∂ 3)) point :=
    pulledBackBoundaryMetric_contDiffWithinAt center data coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) (hregular point hpoint hnonnegative) (htarget point hpoint hnonnegative)
  have hscalar (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff) (hnonnegative : 0 ≤ point 0) :
      ContDiffWithinAt ℝ 2 scalar (range (𝓡∂ 3)) point :=
    shearScalar_contDiffWithinAt_two center coefficient (BoundaryShear.boundaryCoefficient_normal 0 _)
      function (hregular point hpoint hnonnegative) (htarget point hpoint hnonnegative) (hfunction point hpoint hnonnegative)
  have hpositive (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff) (hnonnegative : 0 ≤ point 0) :
      (metric point).PosDef :=
    pulledBackBoundaryMetric_posDef center data coefficient (htarget point hpoint hnonnegative)
      (BoundaryShear.shearDerivative_injective_of_chart coefficient change hformula hforward hinverse
        (hsource point hpoint hnonnegative) ((hregular point hpoint hnonnegative).differentiableAt (by simp)))
  have hsymmetric (point : SpatialPoint) (row column : SpatialIndex) :
      metric point row column = metric point column row := by
    have hold : (metricInBoundaryCoordinates center data (BoundaryShear.shearMap 0 coefficient point)).IsSymm := by
      ext first second
      exact data.metric.symm _ _ _
    exact (BoundaryShear.pulledBackMetric_isSymm 0 coefficient (metricInBoundaryCoordinates center data) point hold).apply column row
  refine ⟨hscalar, ?_, ?_, ?_, ?_⟩
  · intro point hpoint hnonnegative
    apply laplacianFluxVectorWithin_contDiffWithinAt_one (hmetric point hpoint hnonnegative)
      (hscalar point hpoint hnonnegative) (𝓡∂ 3).uniqueDiffOn
    · rwa [range_modelWithCornersEuclideanHalfSpace]
    · exact (hpositive point hpoint hnonnegative).det_pos
  · intro coordinate hpoint hzero
    have htargetPoint : coordinate ∈ (extChartAt (𝓡∂ 3) center.val).target := by
      have h := htarget coordinate hpoint hzero.ge
      rwa [BoundaryShear.shearMap_fix_interface 0 coefficient coordinate hzero] at h
    let point : BoundaryPoint M := ⟨(extChartAt (𝓡∂ 3) center.val).symm coordinate,
      inverse_coordinate_mem_boundary center htargetPoint hzero⟩
    have hpointSource : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source := by
      simpa only [extChartAt_source] using (extChartAt (𝓡∂ 3) center.val).map_target htargetPoint
    have hchartPoint : (extChartAt (𝓡∂ 3) center.val) point.val = coordinate :=
      (extChartAt (𝓡∂ 3) center.val).right_inv htargetPoint
    have hfunctionAt : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point.val := by
      have h := (hfunction coordinate hpoint hzero.ge).mdifferentiableAt (by norm_num)
      change MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function
        ((extChartAt (𝓡∂ 3) center.val).symm (BoundaryShear.shearMap 0 coefficient coordinate)) at h
      rw [BoundaryShear.shearMap_fix_interface 0 coefficient coordinate hzero] at h
      exact h
    have hnormal := shearedScalar_normalDerivative_eq_zero_of_neumann center data function point
      hpointSource hfunctionAt (hneumann point hpointSource (hchartPoint.symm ▸ hpoint))
    change fderivWithin ℝ scalar (range (𝓡∂ 3)) ((extChartAt (𝓡∂ 3) center.val) point.val) (spatialDirection 0) = 0 at hnormal
    rw [hchartPoint] at hnormal
    have hmixed := BoundaryShear.actual_pulledBackMetric_inverse_mixed_zero 0
      (metricInBoundaryCoordinates center data) hzero (metricInBoundaryCoordinates_posDef center data htargetPoint)
    simp only [laplacianFluxVectorWithin]
    apply Finset.sum_eq_zero
    intro index _
    by_cases hindex : index = 0
    · subst index
      change _ * fderivWithin ℝ scalar (range (𝓡∂ 3)) coordinate (spatialDirection 0) = 0
      rw [hnormal, mul_zero]
    · simp only [weightedInverseMetric, Matrix.smul_apply, smul_eq_mul, hmixed.2 index hindex, mul_zero, zero_mul]
  · intro point hpoint hheight
    have hregion := modelHalfSpace_mem_nhds_of_positive hheight
    have hlocal : flux =ᶠ[𝓝 point] laplacianFluxVector metric scalar := by
      filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).mem_nhds hheight] with other hother
      exact laplacianFluxVectorWithin_eq (modelHalfSpace_mem_nhds_of_positive hother)
    have hdivergence : spatialDivergence flux point = spatialDivergence (laplacianFluxVector metric scalar) point := by
      unfold spatialDivergence
      rw [hlocal.fderiv_eq]
    have hpointInterior : point ∈ ((interiorSmoothCoordinateChart center.val).changeCoordinates change hforward hinverse).chart.target := by
      refine ⟨hsource point hpoint hheight.le, ?_⟩
      apply mem_interior_target center
      · change change point ∈ (extChartAt (𝓡∂ 3) center.val).target
        rw [hformula]
        exact htarget point hpoint hheight.le
      · rw [interior_range_modelWithCornersEuclideanHalfSpace]
        change 0 < change point 0
        rw [hformula, BoundaryShear.shearMap_normal 0 coefficient (BoundaryShear.boundaryCoefficient_normal 0 _)]
        exact hheight
    rw [hdivergence, spatialDivergence_laplacianFlux_two
      ((hmetric point hpoint hheight.le).contDiffAt hregion)
      ((hscalar point hpoint hheight.le).contDiffAt hregion) (hpositive point hpoint hheight.le).det_pos hsymmetric,
      ← shearedInterior_laplacian center data coefficient change hformula hforward hinverse hcoefficient function
        hpointInterior (hfunction point hpoint hheight.le)]
  · intro point hpoint hheight
    ext index
    rw [PiLp.toLp_apply]
    change laplacianFluxVectorWithin metric (range (𝓡∂ 3)) scalar point index = _
    rw [laplacianFluxVectorWithin_eq (modelHalfSpace_mem_nhds_of_positive hheight), laplacianFluxVector_eq_weightedPrincipal]
    rfl

theorem exists_uniform_lifted_sheared_energy_and_source_L2
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0 (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hforward : ContDiffOn ℝ ∞ change change.source) (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hcoefficient : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3)) (extChartAt (𝓡∂ 3) center.val).target)
    (cutoff : SpatialPoint → ℝ) (hcutoff : ContDiff ℝ 2 cutoff) (hsupport : HasCompactSupport cutoff)
    (hsource : tsupport cutoff ∩ range (𝓡∂ 3) ⊆ change.source)
    (hnonempty : (tsupport cutoff ∩ range (𝓡∂ 3)).Nonempty)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (base : SpatialPoint) (hbase : base 0 = 0) (radius : ℝ)
    (hone : ∀ point ∈ Metric.ball base radius ∩ NeumannReflection.upperHalfSpace (0 : SpatialIndex),
      cutoff point = 1) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    let parametrization := shearParametrization center coefficient
    ∃ constant ≥ (0 : ℝ), ∀ (function : M → ℝ) (scale bound : ℝ), 0 ≤ bound → |scale| ≤ 1 →
      (∀ point ∈ tsupport cutoff, 0 ≤ point 0 →
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (parametrization point)) →
      (∀ point ∈ tsupport cutoff, 0 < point 0 →
        -data.laplacian function (parametrization point) =
          data.regularizedLaplacianSource (fun other => function other + scale * lift other)
            drift (fun other => scale * regularizer other) (fun other => scale * forcing other)
            (parametrization point) + scale * data.laplacian lift (parametrization point)) →
      (∀ point : BoundaryPoint M, point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source →
        (extChartAt (𝓡∂ 3) center.val) point.val ∈ tsupport cutoff →
          mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = 0) →
      (∀ point ∈ tsupport cutoff, 0 ≤ point 0 → |function (parametrization point)| ≤ bound) →
      (∫ point in Metric.ball base radius ∩ NeumannReflection.upperHalfSpace (0 : SpatialIndex),
        ‖gradient (function ∘ parametrization) point‖ ^ 2) ≤ constant * (1 + bound ^ 2) ∧
      ∃ sourceL2 : MemLp (liftedShearedSource center data coefficient function drift regularizer forcing lift scale)
          2 (volume.restrict (Metric.ball base radius ∩ NeumannReflection.upperHalfSpace (0 : SpatialIndex))),
        ‖sourceL2.toLp (liftedShearedSource center data coefficient function drift regularizer forcing lift scale)‖ ^ 2 ≤
          constant * (1 + bound ^ 2) ∧
        ∃ reflectedSourceL2 : MemLp
            (NeumannReflection.evenExtension 0 (liftedShearedSource center data coefficient function drift regularizer forcing lift scale))
            2 (volume.restrict (Metric.ball base radius)),
          ‖reflectedSourceL2.toLp (NeumannReflection.evenExtension 0
            (liftedShearedSource center data coefficient function drift regularizer forcing lift scale))‖ ^ 2 ≤
              2 * constant * (1 + bound ^ 2) := by
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let parametrization := shearParametrization center coefficient
  let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
  let compact := tsupport cutoff ∩ range (𝓡∂ 3)
  let upper : Set SpatialPoint := {point | 0 < point 0}
  let region := Metric.ball base radius ∩ NeumannReflection.upperHalfSpace (0 : SpatialIndex)
  have hcompact : IsCompact compact := hsupport.inter_right (𝓡∂ 3).isClosed_range
  obtain ⟨ellipticity, hellipticity, fluxBound, hfluxBound, driftBound, hdriftBound, forcingBound, hforcingBound,
      hcoercive, hflux, hgrowth⟩ := exists_sheared_metric_and_lifted_source_bounds center data coefficient
    (BoundaryShear.boundaryCoefficient_normal 0 _) change hformula hforward hinverse hcoefficient hmaps
    compact hcompact hnonempty hsource inter_subset_right drift regularizer forcing lift
    hdrift hregularizer hforcing hlift
  obtain ⟨energyConstant, henergyConstant, henergy⟩ := exists_uniform_halfSpace_cutoff_energy_bound
    cutoff hcutoff hsupport ellipticity driftBound fluxBound forcingBound hellipticity hforcingBound
  let cutoffMass := ∫ point in upper, cutoff point ^ 2
  let sourceConstant := 2 * driftBound ^ 2 * energyConstant + 2 * forcingBound ^ 2 * cutoffMass
  let constant := energyConstant + sourceConstant
  have hcutoffMass : 0 ≤ cutoffMass := integral_nonneg fun point => sq_nonneg _
  have hsourceConstant : 0 ≤ sourceConstant := add_nonneg
    (mul_nonneg (by positivity) henergyConstant) (mul_nonneg (by positivity) hcutoffMass)
  refine ⟨constant, add_nonneg henergyConstant hsourceConstant, ?_⟩
  intro function scale bound hbound hscale hfunction hequation hneumann hfunctionBound
  let scalar := function ∘ parametrization
  let source := liftedShearedSource center data coefficient function drift regularizer forcing lift scale
  let flux := laplacianFluxVectorWithin metric (range (𝓡∂ 3)) scalar
  have hsource' (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff) (hnonnegative : 0 ≤ point 0) :
      point ∈ change.source := hsource ⟨hpoint, by rwa [range_modelWithCornersEuclideanHalfSpace]⟩
  obtain ⟨hscalar, hfluxRegular, hfluxNormal, hfluxDivergence, hfluxVector⟩ :=
    sheared_scalar_flux_properties center data change hformula hforward hinverse hcoefficient hmaps
      function cutoff hsource' hfunction hneumann
  have hdivergence (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff) (hpositive : 0 < point 0) :
      spatialDivergence flux point = -source point := by
    have heq := hequation point hpoint hpositive
    change -data.laplacian function (parametrization point) = _ at heq
    have hlaplacian : data.laplacian function (parametrization point) = -
        (data.regularizedLaplacianSource (fun other => function other + scale * lift other)
          drift (fun other => scale * regularizer other) (fun other => scale * forcing other)
          (parametrization point) + scale * data.laplacian lift (parametrization point)) := by
      linarith only [heq]
    rw [hfluxDivergence point hpoint hpositive, hlaplacian]
    change Real.sqrt (metric point).det * (-_) = -(Real.sqrt (metric point).det * _)
    ring
  have hsourceGrowth (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff) (hpositive : 0 < point 0) :
      |source point| ≤ driftBound * ‖gradient scalar point‖ + forcingBound :=
    hgrowth function scale hscale point ⟨hpoint, by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hpositive.le⟩ hpositive ((hfunction point hpoint hpositive.le).mdifferentiableAt (by norm_num))
  have hcoefficients (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff) (hpositive : 0 < point 0) :
      ellipticity * ‖gradient scalar point‖ ^ 2 ≤ ⟪WithLp.toLp 2 (flux point), gradient scalar point⟫ ∧
      ‖WithLp.toLp 2 (flux point)‖ ≤ fluxBound * ‖gradient scalar point‖ ∧
      |source point| ≤ driftBound * ‖gradient scalar point‖ + forcingBound := by
    have hcompactPoint : point ∈ compact := ⟨hpoint, by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hpositive.le⟩
    rw [hfluxVector point hpoint hpositive]
    exact ⟨hcoercive point hcompactPoint _,
      ((Real.sqrt (metric point).det • coordinatePrincipal metric point).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hflux point hcompactPoint) (norm_nonneg _)),
      hsourceGrowth point hpoint hpositive⟩
  have henergyBound : (∫ point in upper, cutoff point ^ 2 * ‖gradient scalar point‖ ^ 2) ≤
      energyConstant * (1 + bound ^ 2) :=
    henergy scalar source flux bound hbound hscalar hfluxRegular hfluxNormal hdivergence hcoefficients hfunctionBound
  have hwithinGradient : ContinuousOn (gradientWithin scalar (range (𝓡∂ 3))) compact := by
    intro point hpoint
    have hnonnegative : 0 ≤ point 0 := by
      have h := hpoint.2
      rw [range_modelWithCornersEuclideanHalfSpace] at h
      exact h
    change ContinuousWithinAt (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderivWithin ℝ scalar (range (𝓡∂ 3)) other)) compact point
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuousAt.comp_continuousWithinAt
      (((hscalar point hpoint.1 hnonnegative).continuousWithinAt_fderivWithin
        (𝓡∂ 3).uniqueDiffOn (by norm_num) hpoint.2).mono inter_subset_right)
  have henergyWithin : IntegrableOn (fun point => cutoff point ^ 2 *
      ‖gradientWithin scalar (range (𝓡∂ 3)) point‖ ^ 2) upper volume :=
    integrableOn_upper_of_compact_cutoff_support _ cutoff hsupport
      ((hcutoff.continuous.continuousOn.pow 2).mul (hwithinGradient.norm.pow 2)) (by
        intro point hpoint
        simp only [image_eq_zero_of_notMem_tsupport hpoint, zero_pow two_ne_zero, zero_mul])
  have henergyIntegrable : IntegrableOn (fun point => cutoff point ^ 2 * ‖gradient scalar point‖ ^ 2) upper volume := by
    apply henergyWithin.congr_fun _
      (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).measurableSet
    intro point hpoint
    simp only [gradientWithin, gradient, fderivWithin_of_mem_nhds (modelHalfSpace_mem_nhds_of_positive hpoint)]
  have hsourceContinuous : ContinuousOn source compact := by
    intro point hpoint
    have hnonnegative : 0 ≤ point 0 := by
      have h := hpoint.2
      rw [range_modelWithCornersEuclideanHalfSpace] at h
      exact h
    have hregular := (hcoefficient point (hsource hpoint)).contDiffAt (change.open_source.mem_nhds (hsource hpoint))
    have htarget : BoundaryShear.shearMap 0 coefficient point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
      rw [← hformula]
      exact hmaps ⟨hsource hpoint, hpoint.2⟩
    exact (liftedShearedSource_continuousWithinAt center data coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) function drift regularizer forcing lift scale
      hdrift hregularizer hforcing hlift hregular htarget (hfunction point hpoint.1 hnonnegative)).mono inter_subset_right
  have hregionMeasurable : MeasurableSet region :=
    Metric.isOpen_ball.measurableSet.inter (NeumannReflection.measurableSet_upperHalfSpace 0)
  have hregionUpper : region ⊆ upper := inter_subset_right
  obtain ⟨sourceL2, hsourceNorm⟩ := halfSpace_weighted_source_L2_on_cutoff_one source cutoff
    (fun point => ‖gradient scalar point‖) hcutoff.continuous hsupport hsourceContinuous
    driftBound forcingBound (energyConstant * (1 + bound ^ 2)) hdriftBound hforcingBound
    (fun _ _ _ => norm_nonneg _) hsourceGrowth henergyIntegrable henergyBound
    region hregionMeasurable hregionUpper hone
  have hsourceNorm' : ‖sourceL2.toLp source‖ ^ 2 ≤ sourceConstant * (1 + bound ^ 2) := by
    refine hsourceNorm.trans ?_
    have hforcing := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + bound ^ 2 by nlinarith [sq_nonneg bound])
      (show 0 ≤ 2 * forcingBound ^ 2 * cutoffMass by positivity)
    dsimp only [sourceConstant]
    nlinarith
  have hgradientRegion : (∫ point in region, ‖gradient scalar point‖ ^ 2) ≤ energyConstant * (1 + bound ^ 2) := by
    have hequal : (∫ point in region, ‖gradient scalar point‖ ^ 2) =
        ∫ point in region, cutoff point ^ 2 * ‖gradient scalar point‖ ^ 2 := by
      apply setIntegral_congr_fun hregionMeasurable
      intro point hpoint
      change ‖gradient scalar point‖ ^ 2 = cutoff point ^ 2 * ‖gradient scalar point‖ ^ 2
      rw [hone point hpoint, one_pow, one_mul]
    rw [hequal]
    exact (setIntegral_mono_set henergyIntegrable (Eventually.of_forall fun point => by positivity)
      (Eventually.of_forall fun point hpoint => hregionUpper hpoint)).trans henergyBound
  obtain ⟨reflectedSourceL2, hreflectedNorm⟩ := NeumannReflection.memLp_evenExtension_norm_sq_on_ball
    0 radius base hbase sourceL2
  have hconstantEnergy : energyConstant ≤ constant := le_add_of_nonneg_right hsourceConstant
  have hconstantSource : sourceConstant ≤ constant := le_add_of_nonneg_left henergyConstant
  refine ⟨hgradientRegion.trans (mul_le_mul_of_nonneg_right hconstantEnergy (by positivity)), sourceL2,
    hsourceNorm'.trans (mul_le_mul_of_nonneg_right hconstantSource (by positivity)), reflectedSourceL2, ?_⟩
  rw [hreflectedNorm]
  exact (mul_le_mul_of_nonneg_left hsourceNorm' (by norm_num)).trans
    (by nlinarith [mul_le_mul_of_nonneg_right hconstantSource (show 0 ≤ 1 + bound ^ 2 by positivity)])

end BoundaryPoint

end JSPPenrose
