module

public import JSPPenrose.ScalarSourceH1
public import JSPPenrose.BoundaryScalarFlux
public import JSPPenrose.NeumannReflection

/-!
One-sided regularity of the scalar source and reuse of the interior source
estimate. The source uses the within-gradient on the closed half-space.
On the open half-space this agrees locally with the ordinary source.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.RegularizedNorm

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem open_halfBall_ae_eq_closed_halfBall
    (normal : SpatialIndex) (center : SpatialPoint) (radius : ℝ) :
    Metric.ball center radius ∩ {point : SpatialPoint | 0 < point normal} =ᵐ[volume]
      Metric.closedBall center radius ∩ {point : SpatialPoint | 0 ≤ point normal} := by
  have hhalf : {point : SpatialPoint | 0 < point normal} =ᵐ[volume]
      {point : SpatialPoint | 0 ≤ point normal} := by
    apply ae_eq_set.mpr
    constructor
    · have hsubset : {point : SpatialPoint | 0 < point normal} ⊆
          {point : SpatialPoint | 0 ≤ point normal} := by
        intro point hpoint
        change 0 < point normal at hpoint
        change 0 ≤ point normal
        exact hpoint.le
      rw [sdiff_eq_empty.mpr hsubset, measure_empty]
    · refine measure_mono_null
        (t := {point : SpatialPoint | point normal = 0}) ?_
        (NeumannReflection.volume_interface normal)
      intro point hpoint
      exact le_antisymm (le_of_not_gt hpoint.2) hpoint.1
  exact ae_eq_set_inter (euclidean_ball_ae_eq_closedBall center radius) hhalf

def weightedCoordinateSourceWithin (domain : Set SpatialPoint) (coefficient : TensorField)
    (weight regularizer forcing function : SpatialPoint → ℝ) (scale : ℝ) (point : SpatialPoint) : ℝ :=
  weight point * metricValue (Elliptic.matrixCLM (coefficient point))
    (gradientWithin function domain point) (scale * regularizer point) + scale * forcing point

theorem gradientWithin_contDiffOn_one
    {domain : Set SpatialPoint} (hunique : UniqueDiffOn ℝ domain)
    {function : SpatialPoint → ℝ} (hfunction : ContDiffOn ℝ 2 function domain) :
    ContDiffOn ℝ 1 (gradientWithin function domain) domain := by
  change ContDiffOn ℝ 1
    (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderivWithin ℝ function domain point)) domain
  exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (hfunction.fderivWithin hunique (by norm_num))

theorem weightedCoordinateSourceWithin_contDiffOn
    {domain : Set SpatialPoint} (hunique : UniqueDiffOn ℝ domain)
    {coefficient : TensorField} {weight regularizer forcing function : SpatialPoint → ℝ}
    (hcoefficient : ContDiffOn ℝ 1 coefficient domain)
    (hweight : ContDiffOn ℝ 1 weight domain) (hregularizer : ContDiffOn ℝ 1 regularizer domain)
    (hforcing : ContDiffOn ℝ 1 forcing domain) (hfunction : ContDiffOn ℝ 2 function domain)
    (hpositive : ∀ point ∈ domain, ∀ vector : SpatialPoint,
      0 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (scale : ℝ) (hnonzero : ∀ point ∈ domain, scale * regularizer point ≠ 0) :
    ContDiffOn ℝ 1
      (weightedCoordinateSourceWithin domain coefficient weight regularizer forcing function scale) domain := by
  have hgradient := gradientWithin_contDiffOn_one hunique hfunction
  have hoperator : ContDiffOn ℝ 1 (fun point => matrixOperatorMap (coefficient point)) domain :=
    matrixOperatorMap.contDiff.comp_contDiffOn hcoefficient
  have hscaled : ContDiffOn ℝ 1 (fun point => scale * regularizer point) domain :=
    contDiffOn_const.mul hregularizer
  have hsquare := ((hoperator.clm_apply hgradient).inner ℝ hgradient).add (hscaled.pow 2)
  have hnonzeroSquare (point : SpatialPoint) (hpoint : point ∈ domain) :
      ⟪matrixOperatorMap (coefficient point) (gradientWithin function domain point),
        gradientWithin function domain point⟫ + (scale * regularizer point) ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (hpositive point hpoint _)
      (sq_pos_of_ne_zero (hnonzero point hpoint))).ne'
  change ContDiffOn ℝ 1 (fun point => weight point * Real.sqrt
    (⟪matrixOperatorMap (coefficient point) (gradientWithin function domain point),
      gradientWithin function domain point⟫ + (scale * regularizer point) ^ 2) +
      scale * forcing point) domain
  exact (hweight.mul (hsquare.sqrt hnonzeroSquare)).add (contDiffOn_const.mul hforcing)

theorem weightedCoordinateSourceWithin_eventuallyEq
    {domain : Set SpatialPoint} {point : SpatialPoint} (hpoint : domain ∈ 𝓝 point)
    (coefficient : TensorField) (weight regularizer forcing function : SpatialPoint → ℝ) (scale : ℝ) :
    weightedCoordinateSourceWithin domain coefficient weight regularizer forcing function scale =ᶠ[𝓝 point]
      weightedCoordinateSource coefficient weight regularizer forcing function scale := by
  filter_upwards [eventually_mem_nhds_iff.mpr hpoint] with other hother
  have hgradient : gradientWithin function domain other = gradient function other := by
    unfold gradientWithin gradient
    rw [fderivWithin_of_mem_nhds hother]
  simp only [weightedCoordinateSourceWithin, weightedCoordinateSource, hgradient]

theorem weightedCoordinateSourceWithin_partial_square_bound
    {domain : Set SpatialPoint} {point : SpatialPoint} (hpoint : domain ∈ 𝓝 point)
    {coefficient : TensorField} {weight regularizer forcing function : SpatialPoint → ℝ}
    (hcoefficient : ContDiffOn ℝ 1 coefficient domain)
    (hweight : ContDiffOn ℝ 1 weight domain) (hregularizer : ContDiffOn ℝ 1 regularizer domain)
    (hforcing : ContDiffOn ℝ 1 forcing domain) (hfunction : ContDiffOn ℝ 2 function domain)
    (ellipticity bound scale : ℝ) (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound)
    (hscale : |scale| ≤ 1) (hnonzero : scale * regularizer point ≠ 0)
    (hcoercive : ∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
      ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hoperatorBound : ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound)
    (hcoefficientBound : ‖fderiv ℝ coefficient point‖ ≤ bound)
    (hweightBound : |weight point| ≤ bound) (hweightDerivativeBound : ‖fderiv ℝ weight point‖ ≤ bound)
    (hregularizerBound : |regularizer point| ≤ bound)
    (hregularizerDerivativeBound : ‖fderiv ℝ regularizer point‖ ≤ bound)
    (hforcingDerivativeBound : ‖fderiv ℝ forcing point‖ ≤ bound) (index : SpatialIndex) :
    (partialD index (weightedCoordinateSourceWithin domain coefficient weight regularizer forcing function scale)
        point) ^ 2 ≤
      36 * (bound ^ 2 / Real.sqrt ellipticity) ^ 2 *
        (∑ first : SpatialIndex, ∑ second : SpatialIndex,
          (partialD first (partialD second function) point) ^ 2) +
      4 * (‖matrixOperatorMap‖ * bound ^ 2 / (2 * Real.sqrt ellipticity) +
        bound * Real.sqrt bound) ^ 2 * ‖gradient function point‖ ^ 2 +
      4 * (2 * bound ^ 2 + bound) ^ 2 := by
  have hderivative := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection index))
    ((weightedCoordinateSourceWithin_eventuallyEq hpoint coefficient weight regularizer forcing function scale).fderiv_eq
      (𝕜 := ℝ))
  change partialD index (weightedCoordinateSourceWithin domain coefficient weight regularizer forcing function scale)
      point = partialD index (weightedCoordinateSource coefficient weight regularizer forcing function scale) point
      at hderivative
  rw [hderivative]
  exact weightedCoordinateSource_partial_square_bound (hcoefficient.contDiffAt hpoint)
    (hweight.contDiffAt hpoint) (hregularizer.contDiffAt hpoint) (hforcing.contDiffAt hpoint)
    (hfunction.contDiffAt hpoint) ellipticity bound scale hellipticity hbound hscale hnonzero hcoercive
    hoperatorBound hcoefficientBound hweightBound hweightDerivativeBound hregularizerBound
    hregularizerDerivativeBound hforcingDerivativeBound index

theorem weightedCoordinateSourceWithin_hasWeakGradOn_interior
    {domain : Set SpatialPoint} (hunique : UniqueDiffOn ℝ domain)
    {coefficient : TensorField} {weight regularizer forcing function : SpatialPoint → ℝ}
    (hcoefficient : ContDiffOn ℝ 1 coefficient domain)
    (hweight : ContDiffOn ℝ 1 weight domain) (hregularizer : ContDiffOn ℝ 1 regularizer domain)
    (hforcing : ContDiffOn ℝ 1 forcing domain) (hfunction : ContDiffOn ℝ 2 function domain)
    (hpositive : ∀ point ∈ domain, ∀ vector : SpatialPoint,
      0 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (scale : ℝ) (hnonzero : ∀ point ∈ domain, scale * regularizer point ≠ 0) :
    HasWeakGradOn (interior domain)
      (weightedCoordinateSourceWithin domain coefficient weight regularizer forcing function scale)
      (fun index => partialD index
        (weightedCoordinateSourceWithin domain coefficient weight regularizer forcing function scale)) := by
  exact hasWeakGradOn_of_coordinate_contDiffOn isOpen_interior
    ((weightedCoordinateSourceWithin_contDiffOn hunique hcoefficient hweight hregularizer hforcing
      hfunction hpositive scale hnonzero).mono interior_subset)

theorem weightedCoordinateSourceWithin_partial_memLp
    {domain compact : Set SpatialPoint} (hunique : UniqueDiffOn ℝ domain)
    (hcompact : IsCompact compact) (hcompactDomain : compact ⊆ domain)
    (hae : interior domain =ᵐ[volume] compact)
    {coefficient : TensorField} {weight regularizer forcing function : SpatialPoint → ℝ}
    (hcoefficient : ContDiffOn ℝ 1 coefficient domain)
    (hweight : ContDiffOn ℝ 1 weight domain) (hregularizer : ContDiffOn ℝ 1 regularizer domain)
    (hforcing : ContDiffOn ℝ 1 forcing domain) (hfunction : ContDiffOn ℝ 2 function domain)
    (hpositive : ∀ point ∈ domain, ∀ vector : SpatialPoint,
      0 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (scale : ℝ) (hnonzero : ∀ point ∈ domain, scale * regularizer point ≠ 0)
    (index : SpatialIndex) :
    MemLp (fun point => fderivWithin ℝ
      (weightedCoordinateSourceWithin domain coefficient weight regularizer forcing function scale)
      domain point (spatialDirection index)) 2 (volume.restrict compact) ∧
      MemLp (partialD index
        (weightedCoordinateSourceWithin domain coefficient weight regularizer forcing function scale))
        2 (volume.restrict compact) := by
  let source := weightedCoordinateSourceWithin domain coefficient weight regularizer forcing function scale
  have hsmooth : ContDiffOn ℝ 1 source domain := weightedCoordinateSourceWithin_contDiffOn hunique
    hcoefficient hweight hregularizer hforcing hfunction hpositive scale hnonzero
  have hcontinuous : ContinuousOn
      (fun point => fderivWithin ℝ source domain point (spatialDirection index)) domain :=
    (hsmooth.continuousOn_fderivWithin hunique le_rfl).clm_apply continuousOn_const
  have hwithin : MemLp
      (fun point => fderivWithin ℝ source domain point (spatialDirection index))
      2 (volume.restrict compact) :=
    memLp_two_of_continuousOn_compact hcompact.isClosed.measurableSet hcompact Subset.rfl
      (hcontinuous.mono hcompactDomain)
  have hequalInterior :
      (fun point => fderivWithin ℝ source domain point (spatialDirection index)) =ᵐ[volume.restrict (interior domain)]
        partialD index source := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with point hpoint
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hpoint)]
    rfl
  have hequal :
      (fun point => fderivWithin ℝ source domain point (spatialDirection index)) =ᵐ[volume.restrict compact]
        partialD index source := by
    rw [← Measure.restrict_congr_set hae]
    exact hequalInterior
  exact ⟨hwithin, hwithin.ae_eq hequal⟩

end

end JSPPenrose.RegularizedNorm
