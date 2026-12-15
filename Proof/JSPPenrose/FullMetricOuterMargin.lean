import JSPPenrose.FullMetricRescaledControl

/-!
The full-matrix interpolation on its outer region is a small smooth
perturbation of the original actual constraint jets.
-/

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 880000

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Filter Matrix Metric Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def fullOuterMetric (reference difference : TensorField) (pair : ℝ × SpatialPoint) : CovariantTensor :=
  reference pair.2 + (pair.1 * CollarConstraint.gaussianSmoothingCutoff 1) • difference pair.2

def fullOuterMargin (reference difference : TensorField) (tensor : TensorField)
    (pair : ℝ × SpatialPoint) : ℝ :=
  fullRegularMarginJet (fullOuterMetric reference difference pair)
    (fun direction => tensorPartialDerivative direction reference pair.2 +
      (pair.1 * CollarConstraint.gaussianSmoothingCutoff 1) • tensorPartialDerivative direction difference pair.2)
    (fun first second => tensorPartialDerivative first (tensorPartialDerivative second reference) pair.2 +
      (pair.1 * CollarConstraint.gaussianSmoothingCutoff 1) •
        tensorPartialDerivative first (tensorPartialDerivative second difference) pair.2)
    (tensor pair.2) (fun direction => tensorPartialDerivative direction tensor pair.2)

theorem fullOuterMetric_contDiff (reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference) :
    ContDiff ℝ ∞ (fullOuterMetric reference difference) :=
  (hreference.comp contDiff_snd).add ((contDiff_fst.mul contDiff_const).smul (hdifference.comp contDiff_snd))

theorem fullOuterMargin_continuousAt (reference difference : TensorField) (tensor : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (htensor : ContDiff ℝ ∞ tensor) (pair : ℝ × SpatialPoint)
    (hdet : (fullOuterMetric reference difference pair).det ≠ 0) :
    ContinuousAt (fullOuterMargin reference difference tensor) pair := by
  have hfirst : ContDiff ℝ ∞ (fun pair : ℝ × SpatialPoint => fun direction =>
      tensorPartialDerivative direction reference pair.2 +
        (pair.1 * CollarConstraint.gaussianSmoothingCutoff 1) • tensorPartialDerivative direction difference pair.2) := by
    apply contDiff_pi.mpr
    intro direction
    exact ((full_tensorPartial_smooth reference hreference direction).comp contDiff_snd).add
      ((contDiff_fst.mul contDiff_const).smul
        ((full_tensorPartial_smooth difference hdifference direction).comp contDiff_snd))
  have hsecond : ContDiff ℝ ∞ (fun pair : ℝ × SpatialPoint => fun first second =>
      tensorPartialDerivative first (tensorPartialDerivative second reference) pair.2 +
        (pair.1 * CollarConstraint.gaussianSmoothingCutoff 1) •
          tensorPartialDerivative first (tensorPartialDerivative second difference) pair.2) := by
    apply contDiff_pi.mpr
    intro first
    apply contDiff_pi.mpr
    intro second
    exact ((full_tensorPartial_smooth (tensorPartialDerivative second reference)
      (full_tensorPartial_smooth reference hreference second) first).comp contDiff_snd).add
      ((contDiff_fst.mul contDiff_const).smul
        ((full_tensorPartial_smooth (tensorPartialDerivative second difference)
          (full_tensorPartial_smooth difference hdifference second) first).comp contDiff_snd))
  have htensorFirst : ContDiff ℝ ∞ (fun pair : ℝ × SpatialPoint => fun direction =>
      tensorPartialDerivative direction tensor pair.2) := by
    apply contDiff_pi.mpr
    intro direction
    exact (full_tensorPartial_smooth tensor htensor direction).comp contDiff_snd
  exact fullRegularMarginJet_continuousAt
    (fullOuterMetric_contDiff reference difference hreference hdifference).continuous.continuousAt
    hfirst.continuous.continuousAt hsecond.continuous.continuousAt
    (htensor.comp contDiff_snd).continuous.continuousAt htensorFirst.continuous.continuousAt hdet

theorem fullOuterMargin_zero (reference difference : TensorField) (tensor : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (htensor : ContDiff ℝ ∞ tensor)
    (hsymmetric : ∀ point, (reference point).IsSymm)
    (point : SpatialPoint) (hdet : (reference point).det ≠ 0) :
    fullOuterMargin reference difference tensor (0, point) =
      energyDensity reference (fullInverseTraceReversal reference tensor) point -
        Real.sqrt (momentumNormSq reference
          (fullInverseTraceReversal reference tensor) point) := by
  simp only [fullOuterMargin, fullOuterMetric, zero_mul, zero_smul, add_zero]
  exact fullRegularMarginJet_actual reference tensor point hreference.contDiffAt htensor.contDiffAt hdet hsymmetric

private theorem common_outer_radius {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (G : ℝ × X → CovariantTensor) (v : ℝ × X → ℝ) (g : X → ℝ) (gap : ℝ)
    (hg : 0 < gap)
    (hG : ∃ R : ℝ, 0 < R ∧ ∀ t, |t| < R → ∀ p, (G (t,p)).PosDef)
    (hc : ∀ p, ContinuousAt v (0,p))
    (he : ∀ p, v (0,p) = g p)
    (hl : ∀ p, gap ≤ g p) :
    ∃ R : ℝ, 0 < R ∧ ∀ t, |t| < R → ∀ p,
      (G (t,p)).PosDef ∧ gap / 2 < v (t,p) := by
  obtain ⟨r,hr,h⟩ := hG
  obtain ⟨s,hs,h'⟩ := CollarConstraint.compact_continuous_value_lower_near v 0 hc (gap/2)
    (fun p => (half_lt_self hg).trans_le ((hl p).trans_eq (he p).symm))
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro t ht p
  exact ⟨h t (lt_min_iff.mp ht).1 p, h' t (by simpa only [Real.dist_eq,sub_zero]
    using (lt_min_iff.mp ht).2) p⟩

private theorem common_outer_subtype {pts : Set SpatialPoint}
    (G : ℝ × SpatialPoint → CovariantTensor) (v : ℝ × SpatialPoint → ℝ) (gap : ℝ)
    (h : ∃ R : ℝ, 0 < R ∧ ∀ t, |t| < R → ∀ p : pts,
      (G (t,p.val)).PosDef ∧ gap / 2 < v (t,p.val)) :
    ∃ R : ℝ, 0 < R ∧ ∀ t, |t| < R → ∀ p ∈ pts,
      (G (t,p)).PosDef ∧ gap / 2 < v (t,p) := by
  obtain ⟨r,hr,u⟩ := h
  exact ⟨r,hr,fun t ht p hp => u t ht ⟨p,hp⟩⟩

theorem exists_full_outer_margin_control
    (reference difference : TensorField) (tensor : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (htensor : ContDiff ℝ ∞ tensor)
    (hreferenceSymmetric : ∀ point, (reference point).IsSymm)
    (hdifferenceSymmetric : ∀ point, (difference point).IsSymm)
    (points : Set SpatialPoint) (hpoints : IsCompact points)
    (hpositive : ∀ point ∈ points, (reference point).PosDef)
    (gap : ℝ) (hgap : 0 < gap)
    (hmargin : ∀ point ∈ points,
      gap ≤ energyDensity reference (fullInverseTraceReversal reference tensor) point -
        Real.sqrt (momentumNormSq reference
          (fullInverseTraceReversal reference tensor) point)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ parameter, |parameter| < radius → ∀ point ∈ points,
      (fullOuterMetric reference difference (parameter, point)).PosDef ∧
      gap / 2 < fullOuterMargin reference difference tensor (parameter, point) := by
  let : CompactSpace points := isCompact_iff_compactSpace.mp hpoints
  let injectPoints : ℝ × points → ℝ × SpatialPoint := fun pair => (pair.1, pair.2.val)
  have hinjectPoints : Continuous injectPoints := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let metric := fullOuterMetric reference difference ∘ injectPoints
  have hmetric := (fullOuterMetric_contDiff reference difference hreference hdifference).continuous.comp hinjectPoints
  have hmetricSymmetric (parameter : ℝ) (point : points) (first second : SpatialIndex) :
      metric (parameter, point) first second = metric (parameter, point) second first := by
    simp only [metric, injectPoints, Function.comp_apply, fullOuterMetric,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      (hreferenceSymmetric _).apply second first, (hdifferenceSymmetric _).apply second first]
  have hpositiveNear := compact_full_matrix_positive_near metric hmetric
    hmetricSymmetric (fun point => by
      simpa only [metric, injectPoints, Function.comp_apply, fullOuterMetric, zero_mul, zero_smul, add_zero]
        using hpositive point.val point.property)
  let value := fullOuterMargin reference difference tensor ∘ injectPoints
  have hvalueContinuous (point : points) : ContinuousAt value (0, point) := by
    apply (fullOuterMargin_continuousAt reference difference tensor
      hreference hdifference htensor _ ?_).comp hinjectPoints.continuousAt
    simpa only [injectPoints, fullOuterMetric, zero_mul, zero_smul, add_zero]
      using (hpositive point.val point.property).det_pos.ne'
  exact common_outer_subtype (pts := points) (fullOuterMetric reference difference)
    (fullOuterMargin reference difference tensor) gap (common_outer_radius metric value
      (fun p => energyDensity reference (fullInverseTraceReversal reference tensor) p.val -
        Real.sqrt (momentumNormSq reference (fullInverseTraceReversal reference tensor) p.val))
      gap hgap hpositiveNear hvalueContinuous
      (fun p => fullOuterMargin_zero reference difference tensor hreference htensor
        hreferenceSymmetric p.val (hpositive p.val p.property).det_pos.ne')
      (fun p => hmargin p.val p.property))

private theorem outer_endpoint (reference difference tensor : TensorField)
    (scale time : ℝ) (hscale : scale ≠ 0) (htail : 1 ≤ scale * time) (point : SurfacePoint) :
    fullEndpointMargin reference difference tensor (scale⁻¹,scale*time,0,point) =
      fullOuterMargin reference difference tensor (scale⁻¹, leafInclusion time point) := by
  have htime : scale⁻¹ * (scale * time) = time := by
    rw [← mul_assoc, inv_mul_cancel₀ hscale, one_mul]
  unfold fullEndpointMargin fullOuterMargin fullOuterMetric fullRescaledMetric fullRescaledMetricFirst
    fullRescaledMetricSecond gaussianJetPoint
  simp only [htime, CollarConstraint.gaussianSmoothingCutoff_eq_terminal htail,
    zero_mul, zero_smul, add_zero]

theorem fullOuterMargin_actual (reference difference : TensorField) (tensor tensorDifference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (htensor : ContDiff ℝ ∞ tensor) (htensorDifference : ContDiff ℝ ∞ tensorDifference)
    (hreferenceSymmetric : ∀ point, (reference point).IsSymm)
    (hdifferenceSymmetric : ∀ point, (difference point).IsSymm)
    (hreferenceDet : ∀ point, (reference point).det ≠ 0)
    (hrow : ∀ point row, (reference (leafInclusion 0 point))⁻¹ 0 row = if row = 0 then 1 else 0)
    (hzero : ∀ point index, tensorDifference (leafInclusion 0 point) 0 index = 0)
    (left right scale time : ℝ) (horder : left < right) (hright : right ≤ 1)
    (hscale : scale ≠ 0) (htail : 1 ≤ scale * time) (point : SurfacePoint)
    (hdet : (fullSmoothedMetric reference difference scale (leafInclusion time point)).det ≠ 0) :
    let leaf := fullSmoothedMetric reference difference scale
    let momentum := gaussianSmoothedMomentum tensor tensorDifference left right scale
    energyDensity leaf (fullInverseTraceReversal leaf momentum)
        (leafInclusion time point) - Real.sqrt (momentumNormSq leaf
          (fullInverseTraceReversal leaf momentum) (leafInclusion time point)) =
      fullOuterMargin reference difference tensor (scale⁻¹, leafInclusion time point) := by
  have hfirst : deriv CollarConstraint.gaussianSmoothingCutoff (scale * time) = 0 := by
    rw [CollarConstraint.gaussianSmoothingCutoff_deriv, CollarConstraint.gaussianCutoffWeight_eq_zero htail]
  have hsecond : deriv (deriv CollarConstraint.gaussianSmoothingCutoff) (scale * time) = 0 := by
    rw [CollarConstraint.gaussianSmoothingCutoff_secondDerivative,
      CollarConstraint.gaussianCutoffBump_eq_zero (Or.inr htail), mul_zero, neg_zero]
  have hmargin := fullRescaledRegularMargin_actual_constraints reference difference tensor tensorDifference
    hreference hdifference htensor htensorDifference hreferenceSymmetric hdifferenceSymmetric hreferenceDet hrow hzero
    left right scale time hscale point hdet
  dsimp only at hmargin
  refine hmargin.trans ?_
  rw [hsecond, mul_zero, zero_mul, zero_div, sub_zero, hfirst]
  exact (fullRescaledRegularMargin_reference_region reference difference tensor tensorDifference
    left right scale⁻¹ (scale * time) 0 point horder (hright.trans htail)).trans
    (outer_endpoint reference difference tensor scale time hscale htail point)

end

end JSPPenrose.CollarCoordinates
