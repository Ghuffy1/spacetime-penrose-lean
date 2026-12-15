module

public import JSPPenrose.CompactProfileCoefficientExtension
public import JSPPenrose.PositiveMatrixFrame
public import JSPPenrose.CoordinateInitialData
public import JSPPenrose.ScalarCoefficientExtension

/-!
A common cutoff extends the actual inverse metric, density, tensor and
prescribed field, with equality on an open neighborhood of a closed ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Matrix MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise

private theorem cutoff_mul_contDiff
    (cutoff scalar : SpatialPoint → ℝ) (domain : Set SpatialPoint)
    (hcutoff : ContDiff ℝ ∞ cutoff) (hsupport : tsupport cutoff ⊆ domain)
    (hscalar : ∀ point ∈ domain, ContDiffAt ℝ ∞ scalar point) :
    ContDiff ℝ ∞ (fun point => cutoff point * scalar point) := by
  apply contDiff_iff_contDiffAt.mpr
  intro point
  by_cases hp : point ∈ tsupport cutoff
  · exact hcutoff.contDiffAt.mul (hscalar point (hsupport hp))
  · have hzero := notMem_tsupport_iff_eventuallyEq.mp hp
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : SpatialPoint => (0 : ℝ)) point).congr_of_eventuallyEq
    filter_upwards [hzero] with other ho
    simp only [ho, Pi.zero_apply, zero_mul]

private theorem bounded_of_constant_off_compact
    {E : Type*} [NormedAddCommGroup E]
    (function : SpatialPoint → E) (hfunction : Continuous function)
    (compact : Set SpatialPoint) (hcompact : IsCompact compact)
    (constant : E) (hoff : ∀ point ∉ compact, function point = constant) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ point, ‖function point‖ ≤ bound := by
  obtain ⟨raw, hraw⟩ := hcompact.exists_bound_of_continuousOn hfunction.continuousOn
  refine ⟨max (max raw ‖constant‖) 0, le_max_right _ _, ?_⟩
  intro point
  by_cases hp : point ∈ compact
  · exact (hraw point hp).trans ((le_max_left _ _).trans (le_max_left _ _))
  · rw [hoff point hp]
    exact (le_max_right _ _).trans (le_max_left _ _)

theorem exists_metric_profile_extensions
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 ≤ radius)
    (domain : Set SpatialPoint) (hopen : IsOpen domain)
    (hball : closedBall center radius ⊆ domain)
    (base tensor : TensorField) (prescribed : SpatialPoint → ℝ)
    (hbase : ∀ point ∈ domain, ContDiffAt ℝ ∞ base point)
    (htensor : ∀ point ∈ domain, ContDiffAt ℝ ∞ tensor point)
    (hprescribed : ∀ point ∈ domain, ContDiffAt ℝ ∞ prescribed point)
    (hpositive : ∀ point ∈ domain, (base point).PosDef) :
    ∃ (matrixExtension tensorExtension : TensorField)
      (densityExtension prescribedExtension : SpatialPoint → ℝ)
      (neighborhood : Set SpatialPoint),
      IsOpen neighborhood ∧ closedBall center radius ⊆ neighborhood ∧ neighborhood ⊆ domain ∧
      ContDiff ℝ ∞ matrixExtension ∧ ContDiff ℝ ∞ tensorExtension ∧
      ContDiff ℝ ∞ densityExtension ∧ ContDiff ℝ ∞ prescribedExtension ∧
      (∀ point, (matrixExtension point).PosDef) ∧ (∀ point, 0 < densityExtension point) ∧
      EqOn matrixExtension (fun point => (base point)⁻¹) neighborhood ∧
      EqOn densityExtension (fun point => Real.sqrt (base point).det) neighborhood ∧
      EqOn tensorExtension tensor neighborhood ∧ EqOn prescribedExtension prescribed neighborhood ∧
      EqOn (gradient prescribedExtension) (gradient prescribed) neighborhood ∧
      ∃ matrixBound densityLower densityUpper matrixLower frameBound weightBound tensorBound prescribedBound gradientBound : ℝ,
        0 ≤ matrixBound ∧ 0 < densityLower ∧ 0 ≤ densityUpper ∧ 0 < matrixLower ∧
        0 ≤ frameBound ∧ 0 ≤ weightBound ∧ 0 ≤ tensorBound ∧ 0 ≤ prescribedBound ∧ 0 ≤ gradientBound ∧
        (∀ point, ‖Elliptic.matrixCLM (matrixExtension point)‖ ≤ matrixBound) ∧
        (∀ point, |densityExtension point| ≤ densityUpper) ∧
        (∀ point, ‖positiveMatrixFrame (matrixExtension point)‖ ≤ frameBound) ∧
        (∀ point, |Real.sqrt (densityExtension point)| ≤ weightBound) ∧
        (∀ point, ‖CoordinateInitialData.matrixForm (tensorExtension point)‖ ≤ tensorBound) ∧
        (∀ point, |prescribedExtension point| ≤ prescribedBound) ∧
        (∀ point, ‖gradient prescribedExtension point‖ ≤ gradientBound) ∧
        (∀ point ∈ closedBall center radius, densityLower ≤ densityExtension point) ∧
        (∀ point ∈ closedBall center radius, ∀ vector : SpatialPoint,
          matrixLower * ‖vector‖ ^ 2 ≤
            inner ℝ vector (Elliptic.matrixCLM (matrixExtension point) vector)) := by
  classical
  obtain ⟨larger, hlarger, hballLarger, hlargerDomain⟩ :=
    exists_compact_between (isCompact_closedBall center radius) hopen hball
  obtain ⟨cutoff, hcutoff, hcutoffCompact, hcutoffDomain, hcutoffOne, hcutoffRange⟩ :=
    Elliptic.exists_smooth_cutoff_one_on_compact hlarger hopen hlargerDomain
  let originalMatrix := fun point => (base point)⁻¹
  let originalDensity := fun point => Real.sqrt (base point).det
  let matrixExtension := CompactProfileExtension.fullMetricExtension cutoff originalMatrix
  let tensorExtension := CompactProfileExtension.fullTensorExtension cutoff tensor
  let densityExtension := fun point => 1 + cutoff point * (originalDensity point - 1)
  let prescribedExtension := fun point => cutoff point * prescribed point
  let neighborhood := interior larger
  have hmatrixAt (point : SpatialPoint) (hp : point ∈ domain) :
      ContDiffAt ℝ ∞ originalMatrix point :=
    contDiffAt_tensor_inverse (hbase point hp) (hpositive point hp).det_pos.ne'
  have hdensityAt (point : SpatialPoint) (hp : point ∈ domain) :
      ContDiffAt ℝ ∞ originalDensity point := by
    have hentry (first second : SpatialIndex) :
        ContDiffAt ℝ ∞ (fun other => base other first second) point :=
      (tensorEntryMap first second).contDiff.contDiffAt.comp point (hbase point hp)
    exact (contDiffAt_tensor_det hentry).sqrt (hpositive point hp).det_pos.ne'
  have hmatrixSmooth : ContDiff ℝ ∞ matrixExtension :=
    CompactProfileExtension.fullMetricExtension_contDiff cutoff originalMatrix hcutoff domain hcutoffDomain hmatrixAt
  have htensorSmooth : ContDiff ℝ ∞ tensorExtension :=
    CompactProfileExtension.fullTensorExtension_contDiff cutoff tensor hcutoff domain hcutoffDomain htensor
  have hdensitySmooth : ContDiff ℝ ∞ densityExtension :=
    contDiff_const.add (cutoff_mul_contDiff cutoff (fun point => originalDensity point - 1)
      domain hcutoff hcutoffDomain (fun point hp => (hdensityAt point hp).sub contDiffAt_const))
  have hprescribedSmooth : ContDiff ℝ ∞ prescribedExtension :=
    cutoff_mul_contDiff cutoff prescribed domain hcutoff hcutoffDomain hprescribed
  have hmatrixPositive (point : SpatialPoint) : (matrixExtension point).PosDef :=
    CompactProfileExtension.fullMetricExtension_positive cutoff originalMatrix domain hcutoffDomain
      hcutoffRange (fun other ho => (hpositive other ho).inv) point
  have hdensityPositive (point : SpatialPoint) : 0 < densityExtension point := by
    by_cases hz : cutoff point = 0
    · simp only [densityExtension, hz, zero_mul, add_zero]
      norm_num
    · have hp := hcutoffDomain (subset_tsupport cutoff hz)
      have hc : 0 < cutoff point := lt_of_le_of_ne (hcutoffRange point).1 (Ne.symm hz)
      have hd : 0 < originalDensity point := Real.sqrt_pos.mpr (hpositive point hp).det_pos
      have hproduct := mul_pos hc hd
      have hrest : 0 ≤ 1 - cutoff point := sub_nonneg.mpr (hcutoffRange point).2
      dsimp only [densityExtension]
      nlinarith only [hproduct, hrest]
  have hnear (point : SpatialPoint) (hp : point ∈ neighborhood) :
      cutoff =ᶠ[𝓝 point] (fun _ => (1 : ℝ)) := by
    have hmem : larger ∈ 𝓝 point := mem_of_superset (isOpen_interior.mem_nhds hp) interior_subset
    filter_upwards [hmem] with other ho
    exact hcutoffOne other ho
  have hmatrixEq : EqOn matrixExtension originalMatrix neighborhood := by
    intro point hp
    have hc := (hnear point hp).self_of_nhds
    simp only [matrixExtension, CompactProfileExtension.fullMetricExtension, hc, one_smul]
    abel
  have hdensityEq : EqOn densityExtension originalDensity neighborhood := by
    intro point hp
    have hc := (hnear point hp).self_of_nhds
    simp only [densityExtension, hc, one_mul]
    ring
  have htensorEq : EqOn tensorExtension tensor neighborhood := by
    intro point hp
    simp only [tensorExtension, CompactProfileExtension.fullTensorExtension,
      (hnear point hp).self_of_nhds, one_smul]
  have hprescribedEq : EqOn prescribedExtension prescribed neighborhood := by
    intro point hp
    simp only [prescribedExtension, (hnear point hp).self_of_nhds, one_mul]
  have hgradientEq : EqOn (gradient prescribedExtension) (gradient prescribed) neighborhood := by
    intro point hp
    have heq : prescribedExtension =ᶠ[𝓝 point] prescribed := by
      filter_upwards [hnear point hp] with other ho
      simp only [prescribedExtension, ho, one_mul]
    change (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ prescribedExtension point) =
      (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ prescribed point)
    rw [heq.fderiv_eq]
  let support := tsupport cutoff
  have hmatrixOff (point : SpatialPoint) (hp : point ∉ support) : matrixExtension point = 1 := by
    simp only [matrixExtension, CompactProfileExtension.fullMetricExtension,
      image_eq_zero_of_notMem_tsupport hp, zero_smul, add_zero]
  have hdensityOff (point : SpatialPoint) (hp : point ∉ support) : densityExtension point = 1 := by
    simp only [densityExtension, image_eq_zero_of_notMem_tsupport hp, zero_mul, add_zero]
  have htensorOff (point : SpatialPoint) (hp : point ∉ support) : tensorExtension point = 0 := by
    simp only [tensorExtension, CompactProfileExtension.fullTensorExtension,
      image_eq_zero_of_notMem_tsupport hp, zero_smul]
  have hprescribedOff (point : SpatialPoint) (hp : point ∉ support) : prescribedExtension point = 0 := by
    simp only [prescribedExtension, image_eq_zero_of_notMem_tsupport hp, zero_mul]
  have hmatrixMap : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨matrixBound, hmatrixBound, hmatrixNorm⟩ := bounded_of_constant_off_compact
    (fun point => Elliptic.matrixCLM (matrixExtension point))
    (hmatrixMap.comp hmatrixSmooth.continuous) support hcutoffCompact
    (Elliptic.matrixCLM 1) (fun point hp => by rw [hmatrixOff point hp])
  obtain ⟨densityUpper, hdensityUpper, hdensityNorm⟩ := bounded_of_constant_off_compact
    densityExtension hdensitySmooth.continuous support hcutoffCompact 1 hdensityOff
  have hframe := positiveMatrixFrame_continuous matrixExtension hmatrixSmooth.continuous
    (fun point => (hmatrixPositive point).posSemidef)
  obtain ⟨frameBound, hframeBound, hframeNorm⟩ := bounded_of_constant_off_compact
    (fun point => positiveMatrixFrame (matrixExtension point)) hframe support hcutoffCompact
    (positiveMatrixFrame 1) (fun point hp => by rw [hmatrixOff point hp])
  obtain ⟨weightBound, hweightBound, hweightNorm⟩ := bounded_of_constant_off_compact
    (fun point => Real.sqrt (densityExtension point)) (Real.continuous_sqrt.comp hdensitySmooth.continuous)
    support hcutoffCompact (Real.sqrt 1) (fun point hp => by rw [hdensityOff point hp])
  obtain ⟨tensorBound, htensorBound, htensorNorm⟩ := bounded_of_constant_off_compact
    (fun point => CoordinateInitialData.matrixForm (tensorExtension point))
    (CoordinateInitialData.matrixForm_contDiff.continuous.comp htensorSmooth.continuous)
    support hcutoffCompact (CoordinateInitialData.matrixForm 0)
    (fun point hp => by rw [htensorOff point hp])
  obtain ⟨prescribedBound, hprescribedBound, hprescribedNorm⟩ := bounded_of_constant_off_compact
    prescribedExtension hprescribedSmooth.continuous support hcutoffCompact 0 hprescribedOff
  have hgradientSmooth : ContDiff ℝ ∞ (gradient prescribedExtension) := by
    change ContDiff ℝ ∞ (fun point =>
      (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ prescribedExtension point))
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.toContinuousLinearEquiv.contDiff.comp
      (hprescribedSmooth.fderiv_right (by simp))
  have hgradientOff (point : SpatialPoint) (hp : point ∉ support) : gradient prescribedExtension point = 0 := by
    have heq : prescribedExtension =ᶠ[𝓝 point] (fun _ => (0 : ℝ)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with other ho
      simp only [prescribedExtension, ho, Pi.zero_apply, zero_mul]
    change (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ prescribedExtension point) = 0
    rw [heq.fderiv_eq, fderiv_const_apply]
    exact map_zero _
  obtain ⟨gradientBound, hgradientBound, hgradientNorm⟩ := bounded_of_constant_off_compact
    (gradient prescribedExtension) hgradientSmooth.continuous support hcutoffCompact 0 hgradientOff
  have hballNonempty : (closedBall center radius).Nonempty := ⟨center, mem_closedBall_self hradius⟩
  obtain ⟨minimum, hminimum, hdensityMinimum⟩ := (isCompact_closedBall center radius).exists_isMinOn
    hballNonempty hdensitySmooth.continuous.continuousOn
  have hdoubleInverse (point : SpatialPoint) : (matrixExtension point)⁻¹⁻¹ = matrixExtension point :=
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hmatrixPositive point).det_pos.ne')
  obtain ⟨matrixLower, hmatrixLower, helliptic⟩ := Elliptic.exists_uniformlyElliptic_on_compact
    (fun point => Elliptic.matrixCLM (matrixExtension point)) (closedBall center radius)
    (isCompact_closedBall center radius) hballNonempty
    (hmatrixMap.comp hmatrixSmooth.continuous).continuousOn
    (fun point _ => by
      have h := coordinatePrincipal_symmetric (metric := fun other => (matrixExtension other)⁻¹)
        (point := point) (hmatrixPositive point).inv
      simpa only [coordinatePrincipal, hdoubleInverse point] using h)
    (fun point _ vector hv => by
      have h := coordinatePrincipal_positive (metric := fun other => (matrixExtension other)⁻¹)
        (point := point) (hmatrixPositive point).inv vector hv
      simpa only [coordinatePrincipal, hdoubleInverse point] using h)
  refine ⟨matrixExtension, tensorExtension, densityExtension, prescribedExtension, neighborhood,
    isOpen_interior, hballLarger, interior_subset.trans hlargerDomain,
    hmatrixSmooth, htensorSmooth, hdensitySmooth, hprescribedSmooth,
    hmatrixPositive, hdensityPositive, hmatrixEq, hdensityEq, htensorEq, hprescribedEq, hgradientEq,
    matrixBound, densityExtension minimum, densityUpper, matrixLower,
    frameBound, weightBound, tensorBound, prescribedBound, gradientBound,
    hmatrixBound, hdensityPositive minimum, hdensityUpper, hmatrixLower,
    hframeBound, hweightBound, htensorBound, hprescribedBound, hgradientBound,
    hmatrixNorm, ?_, hframeNorm, ?_, htensorNorm, ?_, hgradientNorm,
    (fun point hp => hdensityMinimum hp), ?_⟩
  · intro point
    simpa only [Real.norm_eq_abs] using hdensityNorm point
  · intro point
    simpa only [Real.norm_eq_abs] using hweightNorm point
  · intro point
    simpa only [Real.norm_eq_abs] using hprescribedNorm point
  · intro point hp vector
    simpa only [real_inner_comm] using helliptic.coercive point hp vector

end

end JSPPenrose.CoupledWarp
