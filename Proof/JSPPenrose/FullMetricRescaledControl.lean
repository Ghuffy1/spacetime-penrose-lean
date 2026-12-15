import JSPPenrose.FullMetricEndpointMargin

/-!
Full-matrix positivity, trace gain and a uniform regular constraint
remainder on the compact rescaled transition interval.
-/

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1200000

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Filter Matrix Metric Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise RealInnerProductSpace

theorem compact_full_matrix_positive_near
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (metric : ℝ × X → CovariantTensor) (hcontinuous : Continuous metric)
    (hsymmetric : ∀ parameter point first second,
      metric (parameter, point) first second = metric (parameter, point) second first)
    (hpositive : ∀ point, (metric (0, point)).PosDef) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ parameter, |parameter| < radius →
      ∀ point, (metric (parameter, point)).PosDef := by
  let matrixMap : CovariantTensor →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint :=
    (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.toContinuousLinearMap
  let quadratic : ℝ × (X × sphere (0 : SpatialPoint) 1) → ℝ := fun pair =>
    ⟪pair.2.2.val, matrixMap (metric (pair.1, pair.2.1)) pair.2.2.val⟫
  have hquadratic : Continuous quadratic := by
    exact (continuous_subtype_val.comp continuous_snd.snd).inner
      ((matrixMap.continuous.comp (hcontinuous.comp
        (continuous_fst.prodMk continuous_snd.fst))).clm_apply
          (continuous_subtype_val.comp continuous_snd.snd))
  have hquadraticZero (point : X × sphere (0 : SpatialPoint) 1) :
      0 < quadratic (0, point) := by
    have hvector : (fun index => point.2.val index) ≠ 0 := by
      intro hzero
      have hnorm : ‖point.2.val‖ = 1 := by
        simpa only [mem_sphere, dist_zero_right] using point.2.property
      have hpointZero : point.2.val = 0 := by
        ext index
        exact congrFun hzero index
      simp only [hpointZero, norm_zero] at hnorm
      norm_num at hnorm
    change 0 < ⟪point.2.val, Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (metric (0, point.1)) point.2.val⟫
    rw [Matrix.inner_toEuclideanCLM]
    simpa only [star_trivial] using (hpositive point.1).dotProduct_mulVec_pos hvector
  obtain ⟨margin, radius, hmargin, hradius, hbound⟩ :=
    gaussian_compact_positive_margin quadratic hquadratic hquadraticZero
  refine ⟨radius, hradius, ?_⟩
  intro parameter hparameter point
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.IsHermitian.ext
    intro first second
    simpa only [star_trivial] using hsymmetric parameter point second first
  · intro vector hvector
    let euclidean : SpatialPoint := WithLp.toLp 2 vector
    have hnonzero : euclidean ≠ 0 := by
      intro hzero
      apply hvector
      funext index
      exact congrArg (fun point : SpatialPoint => point index) hzero
    have hnorm : 0 < ‖euclidean‖ := norm_pos_iff.mpr hnonzero
    let unit := ‖euclidean‖⁻¹ • euclidean
    have hunit : unit ∈ sphere (0 : SpatialPoint) 1 := by
      rw [mem_sphere, dist_zero_right]
      exact norm_smul_inv_norm (𝕜 := ℝ) hnonzero
    have hvalue := hbound parameter hparameter (point, ⟨unit, hunit⟩)
    have hstrict : 0 < quadratic (parameter, (point, ⟨unit, hunit⟩)) :=
      hmargin.trans_le hvalue
    have hscale : ‖euclidean‖ • unit = euclidean := by
      simp only [unit, smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
    have hquadraticScale :
        ⟪euclidean, Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (metric (parameter, point)) euclidean⟫ =
          ‖euclidean‖ ^ 2 * quadratic (parameter, (point, ⟨unit, hunit⟩)) := by
      calc
        _ = ⟪‖euclidean‖ • unit,
            Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (metric (parameter, point)) (‖euclidean‖ • unit)⟫ := by rw [hscale]
        _ = _ := by
          change ⟪‖euclidean‖ • unit,
            Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (metric (parameter, point)) (‖euclidean‖ • unit)⟫ =
            ‖euclidean‖ ^ 2 * ⟪unit, Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (metric (parameter, point)) unit⟫
          simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
          ring
    have hpositiveValue := (mul_pos (sq_pos_of_ne_zero hnorm.ne') hstrict)
    rw [← hquadraticScale, Matrix.inner_toEuclideanCLM] at hpositiveValue
    simpa only [euclidean, PiLp.toLp_apply, star_trivial] using hpositiveValue

theorem exists_full_rescaled_control
    (reference difference : TensorField) (tensor tensorDifference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (htensor : ContDiff ℝ ∞ tensor) (htensorDifference : ContDiff ℝ ∞ tensorDifference)
    (hreferenceDet : ∀ point, (reference point).det ≠ 0)
    (hreferenceSymmetric : ∀ point first second, reference point first second = reference point second first)
    (hdifferenceSymmetric : ∀ point first second, difference point first second = difference point second first)
    (points : Set SurfacePoint) (hpoints : IsCompact points)
    (hpositive : ∀ point ∈ points, (reference (leafInclusion 0 point)).PosDef)
    (htrace : ∀ point ∈ points,
      0 < fullNormalTrace (reference (leafInclusion 0 point)) (difference (leafInclusion 0 point)))
    (left right : ℝ) :
    ∃ radius trace bound : ℝ, 0 < radius ∧ 0 < trace ∧ 0 < bound ∧
      ∀ inverseScale rescaledTime cutoffDerivative : ℝ, |inverseScale| ≤ radius →
      rescaledTime ∈ Icc (0 : ℝ) 1 → cutoffDerivative ∈ Icc (0 : ℝ) 1 → ∀ point ∈ points,
        (fullRescaledMetric reference difference
          (inverseScale, rescaledTime, cutoffDerivative, point)).PosDef ∧
        trace ≤ fullNormalTrace
          (fullRescaledMetric reference difference (inverseScale, rescaledTime, cutoffDerivative, point))
          (difference (leafInclusion (inverseScale * rescaledTime) point)) ∧
        |fullRescaledRegularMargin reference difference tensor tensorDifference left right
          (inverseScale, rescaledTime, cutoffDerivative, point)| ≤ bound := by
  let : CompactSpace points := isCompact_iff_compactSpace.mp hpoints
  let X : Type := ↥(Icc (0 : ℝ) 1) × ↥points
  let parameter : ℝ × X → ℝ × ℝ × ℝ × SurfacePoint :=
    fun pair => (pair.1, pair.2.1.val, 0, pair.2.2.val)
  have hparameter : Continuous parameter := by
    dsimp only [parameter, X]
    exact continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd.fst).prodMk
      (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd.snd)))
  let metric : ℝ × X → CovariantTensor := fullRescaledMetric reference difference ∘ parameter
  have hmetric : Continuous metric :=
    (fullRescaledMetric_contDiff reference difference hreference hdifference).continuous.comp hparameter
  have hmetricZero (point : X) : metric (0, point) = reference (leafInclusion 0 point.2.val) := by
    simp only [metric, Function.comp_apply, parameter, fullRescaledMetric,
      gaussianJetPoint, zero_mul, zero_smul, add_zero]
  have hmetricSymmetric (scalar : ℝ) (point : X) (first second : SpatialIndex) :
      metric (scalar, point) first second = metric (scalar, point) second first := by
    simp only [metric, Function.comp_apply, parameter, fullRescaledMetric,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hreferenceSymmetric _ first second, hdifferenceSymmetric _ first second]
  obtain ⟨positiveRadius, hpositiveRadius, hpositiveNear⟩ :=
    compact_full_matrix_positive_near metric hmetric hmetricSymmetric
      (fun point => by rw [hmetricZero]; exact hpositive point.2.val point.2.property)
  let traceValue : ℝ × X → ℝ := fun pair => fullNormalTrace (metric pair)
    (difference (gaussianJetPoint (parameter pair)))
  have htraceContinuous (point : X) : ContinuousAt traceValue (0, point) := by
    have hdet : (metric (0, point)).det ≠ 0 := by
      rw [hmetricZero]
      exact (hpositive point.2.val point.2.property).det_pos.ne'
    have hinverse : ContinuousAt (fun pair => (metric pair)⁻¹) (0, point) := by
      apply (continuousAt_matrix_inv (metric (0, point)) ?_).comp hmetric.continuousAt
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet
    have hdifferencePoint : Continuous (fun pair => difference (gaussianJetPoint (parameter pair))) :=
      hdifference.continuous.comp (gaussianJetPoint_contDiff.continuous.comp hparameter)
    unfold traceValue fullNormalTrace
    refine seamJetSum (fun i => seamJetSum (fun j => ?_))
    exact (((seamEntry hinverse 0 0).mul (seamEntry hinverse i j)).sub
      ((seamEntry hinverse 0 i).mul (seamEntry hinverse 0 j))).mul
        (seamEntry hdifferencePoint.continuousAt i j)
  obtain ⟨trace, traceRadius, htracePositive, htraceRadius, htraceNear⟩ :=
    CollarConstraint.compact_continuous_positive_margin traceValue 0 htraceContinuous
      (fun point => by
        simpa only [traceValue, hmetricZero, parameter, gaussianJetPoint, zero_mul]
          using htrace point.2.val point.2.property)
  let radius := min positiveRadius traceRadius / 2
  have hradius : 0 < radius := half_pos (lt_min hpositiveRadius htraceRadius)
  have hsmall {scalar : ℝ} (hscalar : |scalar| ≤ radius) :
      |scalar| < positiveRadius ∧ |scalar| < traceRadius := by
    dsimp only [radius] at hscalar
    constructor <;> linarith only [hscalar, min_le_left positiveRadius traceRadius,
      min_le_right positiveRadius traceRadius, hpositiveRadius, htraceRadius]
  let region : Set (ℝ × ℝ × ℝ × SurfacePoint) :=
    Icc (-radius) radius ×ˢ (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ points))
  have hregion : IsCompact region := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod hpoints))
  have hregular : ContinuousOn
      (fullRescaledRegularMargin reference difference tensor tensorDifference left right) region := by
    intro pair hpair
    have hscalar : |pair.1| ≤ radius := abs_le.mpr hpair.1
    have hpositivePair := hpositiveNear pair.1 (hsmall hscalar).1
      (⟨pair.2.1, hpair.2.1⟩, ⟨pair.2.2.2, hpair.2.2.2⟩)
    have hdet : (fullRescaledMetric reference difference pair).det ≠ 0 := by
      exact hpositivePair.det_pos.ne'
    exact (fullRescaledRegularMargin_continuousAt reference difference tensor tensorDifference
      hreference hdifference htensor htensorDifference hreferenceDet left right pair hdet).continuousWithinAt
  obtain ⟨bound, hbound, hboundAll⟩ :=
    CollarConstraint.compact_continuous_uniform_bound hregion _ hregular
  refine ⟨radius, trace, bound, hradius, htracePositive, hbound, ?_⟩
  intro scalar time cutoffDerivative hscalar htime hcutoff point hpoint
  have hsmallScalar := hsmall hscalar
  have hpositivePoint := hpositiveNear scalar hsmallScalar.1 (⟨time, htime⟩, ⟨point, hpoint⟩)
  have htracePoint := htraceNear scalar
    (by simpa only [Real.dist_eq, sub_zero] using hsmallScalar.2) (⟨time, htime⟩, ⟨point, hpoint⟩)
  refine ⟨hpositivePoint, htracePoint, ?_⟩
  exact hboundAll (scalar, time, cutoffDerivative, point)
    ⟨abs_le.mp hscalar, htime, hcutoff, hpoint⟩

end

end JSPPenrose.CollarCoordinates
