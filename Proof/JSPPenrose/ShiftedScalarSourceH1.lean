module

public import JSPPenrose.SourceEvenExtensionH1
public import JSPPenrose.LocalNormalizedScalarEquation
public import JSPPenrose.CompactCoordinateCover

/-!
The homogeneous-Neumann unknown w has the source evaluated at w+s*l.
These identities retain that shift and bound its first and second
coordinate derivatives by those of w and of the fixed lift l.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding

theorem coordinate_gradient_affine_lift_at
    {function lift : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfunction : DifferentiableAt ℝ function point) (hlift : DifferentiableAt ℝ lift point)
    (scale : ℝ) :
    gradient (fun other => function other + scale * lift other) point =
      gradient function point + scale • gradient lift point := by
  simp only [gradient, fderiv_fun_add hfunction (hlift.const_mul scale),
    fderiv_const_mul hlift scale, map_add, map_smul]

theorem coordinate_partial_affine_lift_at
    {function lift : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfunction : DifferentiableAt ℝ function point) (hlift : DifferentiableAt ℝ lift point)
    (scale : ℝ) (index : SpatialIndex) :
    partialD index (fun other => function other + scale * lift other) point =
      partialD index function point + scale * partialD index lift point := by
  simp only [partialD, fderiv_fun_add hfunction (hlift.const_mul scale),
    fderiv_const_mul hlift scale, _root_.add_apply, _root_.smul_apply, smul_eq_mul]

theorem coordinate_secondPartial_affine_lift_at
    {function lift : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfunction : ContDiffAt ℝ 2 function point) (hlift : ContDiffAt ℝ 2 lift point)
    (scale : ℝ) (first second : SpatialIndex) :
    partialD first (partialD second (fun other => function other + scale * lift other)) point =
      partialD first (partialD second function) point + scale * partialD first (partialD second lift) point := by
  have hfunctionNear := hfunction.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞)
  have hliftNear := hlift.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞)
  have hpartialEq : partialD second (fun other => function other + scale * lift other) =ᶠ[𝓝 point]
      (fun other => partialD second function other + scale * partialD second lift other) := by
    filter_upwards [hfunctionNear, hliftNear] with other hfunctionOther hliftOther
    exact coordinate_partial_affine_lift_at (hfunctionOther.differentiableAt (by norm_num))
      (hliftOther.differentiableAt (by norm_num)) scale second
  have hfirstPartial : DifferentiableAt ℝ (partialD second function) point :=
    ((hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hliftPartial : DifferentiableAt ℝ (partialD second lift) point :=
    ((hlift.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  change fderiv ℝ (partialD second (fun other => function other + scale * lift other)) point
    (spatialDirection first) = _
  rw [hpartialEq.fderiv_eq]
  exact coordinate_partial_affine_lift_at hfirstPartial hliftPartial scale first

theorem coordinate_affine_lift_gradient_sq_le
    {function lift : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfunction : DifferentiableAt ℝ function point) (hlift : DifferentiableAt ℝ lift point)
    (scale : ℝ) (hscale : |scale| ≤ 1) :
    ‖gradient (fun other => function other + scale * lift other) point‖ ^ 2 ≤
      2 * ‖gradient function point‖ ^ 2 + 2 * ‖gradient lift point‖ ^ 2 := by
  rw [coordinate_gradient_affine_lift_at hfunction hlift scale]
  have hliftNorm : ‖scale • gradient lift point‖ ≤ ‖gradient lift point‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hscale (norm_nonneg (gradient lift point))
  have hnorm := (norm_add_le (gradient function point) (scale • gradient lift point)).trans
    (add_le_add le_rfl hliftNorm)
  have hsquare := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hnorm
  nlinarith [sq_nonneg (‖gradient function point‖ - ‖gradient lift point‖)]

theorem coordinate_affine_lift_hessian_sq_le
    {function lift : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfunction : ContDiffAt ℝ 2 function point) (hlift : ContDiffAt ℝ 2 lift point)
    (scale : ℝ) (hscale : |scale| ≤ 1) :
    (∑ first : SpatialIndex, ∑ second : SpatialIndex,
      (partialD first (partialD second (fun other => function other + scale * lift other)) point) ^ 2) ≤
      2 * (∑ first : SpatialIndex, ∑ second : SpatialIndex,
        (partialD first (partialD second function) point) ^ 2) +
      2 * (∑ first : SpatialIndex, ∑ second : SpatialIndex,
        (partialD first (partialD second lift) point) ^ 2) := by
  have hentry (first second : SpatialIndex) :
      (partialD first (partialD second (fun other => function other + scale * lift other)) point) ^ 2 ≤
        2 * (partialD first (partialD second function) point) ^ 2 +
          2 * (partialD first (partialD second lift) point) ^ 2 := by
    rw [coordinate_secondPartial_affine_lift_at hfunction hlift scale first second]
    have hscaleSquare : scale ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg scale) zero_le_one).mpr hscale
    have hproduct : (scale * partialD first (partialD second lift) point) ^ 2 ≤
        (partialD first (partialD second lift) point) ^ 2 := by
      rw [mul_pow]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hscaleSquare
        (sq_nonneg (partialD first (partialD second lift) point))
    nlinarith [sq_nonneg (partialD first (partialD second function) point -
      scale * partialD first (partialD second lift) point)]
  calc
    _ ≤ ∑ first : SpatialIndex, ∑ second : SpatialIndex,
        (2 * (partialD first (partialD second function) point) ^ 2 +
          2 * (partialD first (partialD second lift) point) ^ 2) :=
      Finset.sum_le_sum fun first _ => Finset.sum_le_sum fun second _ => hentry first second
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

theorem affine_lift_integral_bound
    {region : Set SpatialPoint} {first second shifted : SpatialPoint → ℝ}
    (hfirst : Integrable first (volume.restrict region))
    (hsecond : Integrable second (volume.restrict region))
    (hshifted : Integrable shifted (volume.restrict region))
    (hpointwise : ∀ᵐ point ∂(volume.restrict region), shifted point ≤ 2 * first point + 2 * second point)
    (firstBound secondBound : ℝ)
    (hfirstBound : (∫ point in region, first point) ≤ firstBound)
    (hsecondBound : (∫ point in region, second point) ≤ secondBound) :
    (∫ point in region, shifted point) ≤ 2 * firstBound + 2 * secondBound := by
  have h := integral_mono_ae hshifted ((hfirst.const_mul 2).add (hsecond.const_mul 2)) hpointwise
  rw [integral_add' (hfirst.const_mul 2) (hsecond.const_mul 2)] at h
  simp only [integral_const_mul] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hfirstBound (by norm_num))
    (mul_le_mul_of_nonneg_left hsecondBound (by norm_num)))

theorem integrable_coordinate_gradient_and_hessian_on_upperHalfBall
    (base : SpatialPoint) (radius : ℝ) (hbase : base 0 = 0) (hradius : 0 < radius)
    {function : SpatialPoint → ℝ}
    (hfunction : ContDiffOn ℝ 2 function
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0})) :
    IntegrableOn (fun point => ‖gradient function point‖ ^ 2)
      (Metric.ball base radius ∩ NeumannReflection.upperHalfSpace 0) volume ∧
    IntegrableOn (fun point => ∑ first : SpatialIndex, ∑ second : SpatialIndex,
      (partialD first (partialD second function) point) ^ 2)
      (Metric.ball base radius ∩ NeumannReflection.upperHalfSpace 0) volume := by
  let domain := Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}
  let upper := Metric.ball base radius ∩ NeumannReflection.upperHalfSpace 0
  have hbaseRange : base ∈ range (𝓡∂ 3) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hbase.ge
  have hunique : UniqueDiffOn ℝ domain := by
    simpa only [domain, range_modelWithCornersEuclideanHalfSpace] using
      uniqueDiffOn_closedBall_inter_halfSpace hbaseRange hradius
  have hupperOpen : IsOpen upper := Metric.isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hsubset : upper ⊆ domain := by
    intro point hpoint
    refine ⟨Metric.ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point 0
    have hpositive : 0 < point 0 := hpoint.2
    exact hpositive.le
  have hneighborhood (point : SpatialPoint) (hpoint : point ∈ upper) : domain ∈ 𝓝 point :=
    Filter.mem_of_superset (hupperOpen.mem_nhds hpoint) hsubset
  have hcompact : IsCompact domain := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  let : IsFiniteMeasure (volume.restrict upper) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsubset).trans_lt hcompact.measure_lt_top⟩
  have hfirstSmooth (index : SpatialIndex) : ContDiffOn ℝ 1
      (fun point => fderivWithin ℝ function domain point (spatialDirection index)) domain :=
    (hfunction.fderivWithin hunique (by norm_num)).clm_apply contDiffOn_const
  have hfirstEq (index : SpatialIndex) (point : SpatialPoint) (hpoint : point ∈ upper) :
      fderivWithin ℝ function domain point (spatialDirection index) = partialD index function point := by
    rw [fderivWithin_of_mem_nhds (hneighborhood point hpoint)]
    rfl
  have hfirstL2 (index : SpatialIndex) : MemLp (partialD index function) 2 (volume.restrict upper) := by
    have hwithin := memLp_two_of_continuousOn_compact hupperOpen.measurableSet hcompact hsubset
      (hfirstSmooth index).continuousOn
    apply hwithin.ae_eq
    exact ae_restrict_of_forall_mem hupperOpen.measurableSet fun point hpoint => hfirstEq index point hpoint
  have hsecondL2 (first second : SpatialIndex) :
      MemLp (partialD first (partialD second function)) 2 (volume.restrict upper) := by
    let firstWithin := fun point => fderivWithin ℝ function domain point (spatialDirection second)
    have hcontinuous : ContinuousOn
        (fun point => fderivWithin ℝ firstWithin domain point (spatialDirection first)) domain :=
      ((hfirstSmooth second).continuousOn_fderivWithin hunique le_rfl).clm_apply continuousOn_const
    have hwithin := memLp_two_of_continuousOn_compact hupperOpen.measurableSet hcompact hsubset hcontinuous
    apply hwithin.ae_eq
    filter_upwards [ae_restrict_mem hupperOpen.measurableSet] with point hpoint
    have hfirstGerm : firstWithin =ᶠ[𝓝 point] partialD second function := by
      filter_upwards [hupperOpen.mem_nhds hpoint] with other hother
      exact hfirstEq second other hother
    rw [fderivWithin_of_mem_nhds (hneighborhood point hpoint), hfirstGerm.fderiv_eq]
    rfl
  constructor
  · have hsum : Integrable (fun point => ∑ index : SpatialIndex, (partialD index function point) ^ 2)
        (volume.restrict upper) := integrable_finsetSum _ fun index _ => (hfirstL2 index).integrable_sq
    apply hsum.congr
    exact Eventually.of_forall fun point => by
      change (∑ index : SpatialIndex, (partialD index function point) ^ 2) =
        ‖gradient function point‖ ^ 2
      rw [EuclideanSpace.real_norm_sq_eq]
      simp_rw [gradient_coordinate_apply]
      rfl
  · exact integrable_finsetSum _ fun first _ => integrable_finsetSum _ fun second _ =>
      (hsecondL2 first second).integrable_sq

namespace RegularizedNorm

def shiftedWeightedCoordinateSourceWithin (domain : Set SpatialPoint) (coefficient : TensorField)
    (weight regularizer forcing lift function : SpatialPoint → ℝ) (scale : ℝ) : SpatialPoint → ℝ :=
  weightedCoordinateSourceWithin domain coefficient weight regularizer forcing
    (fun point => function point + scale * lift point) scale

theorem shiftedWeightedCoordinateSourceWithin_eq_at
    {domain : Set SpatialPoint} (hunique : UniqueDiffOn ℝ domain)
    (coefficient : TensorField) (weight regularizer forcing lift function : SpatialPoint → ℝ)
    (scale : ℝ) {point : SpatialPoint} (hpoint : point ∈ domain)
    (hfunction : DifferentiableWithinAt ℝ function domain point)
    (hlift : DifferentiableWithinAt ℝ lift domain point) :
    shiftedWeightedCoordinateSourceWithin domain coefficient weight regularizer forcing lift function scale point =
      weight point * metricValue (Elliptic.matrixCLM (coefficient point))
        (gradientWithin function domain point + scale • gradientWithin lift domain point)
        (scale * regularizer point) + scale * forcing point := by
  have hderivative : fderivWithin ℝ (fun other => function other + scale * lift other) domain point =
      fderivWithin ℝ function domain point + scale • fderivWithin ℝ lift domain point := by
    rw [fderivWithin_fun_add (hunique point hpoint) hfunction (hlift.const_mul scale),
      fderivWithin_const_mul (hunique point hpoint) hlift scale]
  simp only [shiftedWeightedCoordinateSourceWithin, weightedCoordinateSourceWithin, gradientWithin,
    hderivative, map_add, map_smul]

theorem shiftedWeightedCoordinateSourceWithin_evenExtension_H1
    (base : SpatialPoint) (radius ellipticity coefficientBound : ℝ)
    (hbase : base 0 = 0) (hradius : 0 < radius)
    (hellipticity : 0 < ellipticity) (hcoefficientBoundNonnegative : 0 ≤ coefficientBound)
    (coefficient : TensorField) (weight regularizer forcing lift : SpatialPoint → ℝ)
    (hcoefficient : ContDiffOn ℝ 1 coefficient
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hweight : ContDiffOn ℝ 1 weight
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hregularizer : ContDiffOn ℝ 1 regularizer
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hforcing : ContDiffOn ℝ 1 forcing
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hlift : ContDiffOn ℝ 2 lift
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hcoercive : ∀ point ∈ Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0},
      ∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hoperatorBound : ∀ point ∈ Metric.ball base radius ∩ NeumannReflection.upperHalfSpace 0,
      ‖Elliptic.matrixCLM (coefficient point)‖ ≤ coefficientBound)
    (hcoefficientBound : ∀ point ∈ Metric.ball base radius ∩ NeumannReflection.upperHalfSpace 0,
      ‖fderiv ℝ coefficient point‖ ≤ coefficientBound)
    (hweightBound : ∀ point ∈ Metric.ball base radius ∩ NeumannReflection.upperHalfSpace 0,
      |weight point| ≤ coefficientBound)
    (hweightDerivativeBound : ∀ point ∈ Metric.ball base radius ∩ NeumannReflection.upperHalfSpace 0,
      ‖fderiv ℝ weight point‖ ≤ coefficientBound)
    (hregularizerBound : ∀ point ∈ Metric.ball base radius ∩ NeumannReflection.upperHalfSpace 0,
      |regularizer point| ≤ coefficientBound)
    (hregularizerDerivativeBound : ∀ point ∈ Metric.ball base radius ∩ NeumannReflection.upperHalfSpace 0,
      ‖fderiv ℝ regularizer point‖ ≤ coefficientBound)
    (hforcingBound : ∀ point ∈ Metric.ball base radius ∩ NeumannReflection.upperHalfSpace 0,
      |forcing point| ≤ coefficientBound)
    (hforcingDerivativeBound : ∀ point ∈ Metric.ball base radius ∩ NeumannReflection.upperHalfSpace 0,
      ‖fderiv ℝ forcing point‖ ≤ coefficientBound)
    (function : SpatialPoint → ℝ) (scale gradientBound hessianBound liftGradientBound liftHessianBound : ℝ)
    (hscale : |scale| ≤ 1)
    (hfunction : ContDiffOn ℝ 2 function
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hnonzero : ∀ point ∈ Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0},
      scale * regularizer point ≠ 0)
    (hgradientBound : (∫ point in Metric.ball base radius ∩ NeumannReflection.upperHalfSpace 0,
      ‖gradient function point‖ ^ 2) ≤ gradientBound)
    (hhessianBound : (∫ point in Metric.ball base radius ∩ NeumannReflection.upperHalfSpace 0,
      ∑ first : SpatialIndex, ∑ second : SpatialIndex,
        (partialD first (partialD second function) point) ^ 2) ≤ hessianBound)
    (hliftGradientBound : (∫ point in Metric.ball base radius ∩ NeumannReflection.upperHalfSpace 0,
      ‖gradient lift point‖ ^ 2) ≤ liftGradientBound)
    (hliftHessianBound : (∫ point in Metric.ball base radius ∩ NeumannReflection.upperHalfSpace 0,
      ∑ first : SpatialIndex, ∑ second : SpatialIndex,
        (partialD first (partialD second lift) point) ^ 2) ≤ liftHessianBound) :
    let source := shiftedWeightedCoordinateSourceWithin
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0})
      coefficient weight regularizer forcing lift function scale
    let mass := ∫ _point : SpatialPoint in Metric.ball base radius ∩ NeumannReflection.upperHalfSpace 0, (1 : ℝ)
    HasWeakGradOn (Metric.ball base radius) (NeumannReflection.evenExtension 0 source)
      (NeumannReflection.gradientExtension 0 (fun index => partialD index source)) ∧
    ∃ hsource : MemLp (NeumannReflection.evenExtension 0 source) 2 (volume.restrict (Metric.ball base radius)),
      ‖hsource.toLp (NeumannReflection.evenExtension 0 source)‖ ^ 2 ≤
        8 * (coefficientBound * Real.sqrt coefficientBound) ^ 2 * (gradientBound + liftGradientBound) +
          4 * (coefficientBound ^ 2 + coefficientBound) ^ 2 * mass ∧
      ∀ index, ∃ hderivative : MemLp
          (NeumannReflection.gradientExtension 0 (fun coordinate => partialD coordinate source) index) 2
          (volume.restrict (Metric.ball base radius)),
        ‖hderivative.toLp
          (NeumannReflection.gradientExtension 0 (fun coordinate => partialD coordinate source) index)‖ ^ 2 ≤
          144 * (coefficientBound ^ 2 / Real.sqrt ellipticity) ^ 2 * (hessianBound + liftHessianBound) +
            16 * (‖matrixOperatorMap‖ * coefficientBound ^ 2 / (2 * Real.sqrt ellipticity) +
              coefficientBound * Real.sqrt coefficientBound) ^ 2 * (gradientBound + liftGradientBound) +
            8 * (2 * coefficientBound ^ 2 + coefficientBound) ^ 2 * mass := by
  let domain := Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}
  let upper := Metric.ball base radius ∩ NeumannReflection.upperHalfSpace 0
  let shifted := fun point => function point + scale * lift point
  have hshifted : ContDiffOn ℝ 2 shifted domain := hfunction.add (contDiffOn_const.mul hlift)
  have hupperOpen : IsOpen upper := Metric.isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hsubset : upper ⊆ domain := by
    intro point hpoint
    refine ⟨Metric.ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point 0
    have hpositive : 0 < point 0 := hpoint.2
    exact hpositive.le
  have hneighborhood (point : SpatialPoint) (hpoint : point ∈ upper) : domain ∈ 𝓝 point :=
    Filter.mem_of_superset (hupperOpen.mem_nhds hpoint) hsubset
  obtain ⟨hgradientIntegrable, hhessianIntegrable⟩ :=
    integrable_coordinate_gradient_and_hessian_on_upperHalfBall base radius hbase hradius hfunction
  obtain ⟨hliftGradientIntegrable, hliftHessianIntegrable⟩ :=
    integrable_coordinate_gradient_and_hessian_on_upperHalfBall base radius hbase hradius hlift
  obtain ⟨hshiftedGradientIntegrable, hshiftedHessianIntegrable⟩ :=
    integrable_coordinate_gradient_and_hessian_on_upperHalfBall base radius hbase hradius hshifted
  have hshiftedGradientBound : (∫ point in upper, ‖gradient shifted point‖ ^ 2) ≤
      2 * gradientBound + 2 * liftGradientBound :=
    affine_lift_integral_bound hgradientIntegrable hliftGradientIntegrable hshiftedGradientIntegrable
      (ae_restrict_of_forall_mem hupperOpen.measurableSet fun point hpoint =>
        coordinate_affine_lift_gradient_sq_le
          ((hfunction.contDiffAt (hneighborhood point hpoint)).differentiableAt (by norm_num))
          ((hlift.contDiffAt (hneighborhood point hpoint)).differentiableAt (by norm_num)) scale hscale)
      gradientBound liftGradientBound hgradientBound hliftGradientBound
  have hshiftedHessianBound : (∫ point in upper, ∑ first : SpatialIndex, ∑ second : SpatialIndex,
      (partialD first (partialD second shifted) point) ^ 2) ≤
      2 * hessianBound + 2 * liftHessianBound :=
    affine_lift_integral_bound hhessianIntegrable hliftHessianIntegrable hshiftedHessianIntegrable
      (ae_restrict_of_forall_mem hupperOpen.measurableSet fun point hpoint =>
        coordinate_affine_lift_hessian_sq_le (hfunction.contDiffAt (hneighborhood point hpoint))
          (hlift.contDiffAt (hneighborhood point hpoint)) scale hscale)
      hessianBound liftHessianBound hhessianBound hliftHessianBound
  obtain ⟨hweak, hsource, hsourceBound, hderivative⟩ :=
    weightedCoordinateSourceWithin_evenExtension_H1_of_H2_bounds base radius ellipticity coefficientBound
      hbase hradius hellipticity hcoefficientBoundNonnegative coefficient weight regularizer forcing
      hcoefficient hweight hregularizer hforcing hcoercive hoperatorBound hcoefficientBound
      hweightBound hweightDerivativeBound hregularizerBound hregularizerDerivativeBound
      hforcingBound hforcingDerivativeBound shifted scale
      (2 * gradientBound + 2 * liftGradientBound) (2 * hessianBound + 2 * liftHessianBound)
      hscale hshifted hnonzero hshiftedGradientIntegrable hshiftedHessianIntegrable
      hshiftedGradientBound hshiftedHessianBound
  refine ⟨hweak, hsource, ?_, ?_⟩
  · change ‖hsource.toLp (NeumannReflection.evenExtension 0
      (weightedCoordinateSourceWithin domain coefficient weight regularizer forcing shifted scale))‖ ^ 2 ≤ _
    refine hsourceBound.trans_eq ?_
    ring
  · intro index
    obtain ⟨hderivative, hderivativeBound⟩ := hderivative index
    refine ⟨hderivative, ?_⟩
    change ‖hderivative.toLp (NeumannReflection.gradientExtension 0
      (fun coordinate => partialD coordinate
        (weightedCoordinateSourceWithin domain coefficient weight regularizer forcing shifted scale)) index)‖ ^ 2 ≤ _
    refine hderivativeBound.trans_eq ?_
    ring

end RegularizedNorm

end

end JSPPenrose
