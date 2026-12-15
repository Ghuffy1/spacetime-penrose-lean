import JSPPenrose.SeamJetBasics
import JSPPenrose.SeamMomentumFacts
import JSPPenrose.SeamCompactMargins
import JSPPenrose.FullMetricConstraintMargin

/-!
The full-metric regular remainder agrees with the actual one-sided
constraints at inverse scale zero. Its endpoint comparison follows from
the original strict margins and compact continuity.
-/

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 680000

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Filter Matrix Metric Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def fullEndpointMargin (reference difference tensor : TensorField)
    (parameter : ℝ × ℝ × ℝ × SurfacePoint) : ℝ :=
  fullRegularMarginJet (fullRescaledMetric reference difference parameter)
    (fullRescaledMetricFirst reference difference parameter)
    (fullRescaledMetricSecond reference difference parameter)
    (tensor (gaussianJetPoint parameter))
    (fun direction => tensorPartialDerivative direction tensor (gaussianJetPoint parameter))

theorem fullEndpointMargin_continuousAt (reference difference tensor : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (htensor : ContDiff ℝ ∞ tensor) (parameter : ℝ × ℝ × ℝ × SurfacePoint)
    (hdet : (fullRescaledMetric reference difference parameter).det ≠ 0) :
    ContinuousAt (fullEndpointMargin reference difference tensor) parameter := by
  have hfirst : ContDiff ℝ ∞ (fullRescaledMetricFirst reference difference) := by
    apply contDiff_pi.mpr
    intro direction
    exact fullRescaledMetricFirst_contDiff reference difference hreference hdifference direction
  have hsecond : ContDiff ℝ ∞ (fullRescaledMetricSecond reference difference) := by
    apply contDiff_pi.mpr
    intro first
    apply contDiff_pi.mpr
    intro second
    exact fullRescaledMetricSecond_contDiff reference difference hreference hdifference first second
  have htensorFirst : ContDiff ℝ ∞
      (fun parameter direction => tensorPartialDerivative direction tensor (gaussianJetPoint parameter)) := by
    apply contDiff_pi.mpr
    intro direction
    exact (full_tensorPartial_smooth tensor htensor direction).comp gaussianJetPoint_contDiff
  exact fullRegularMarginJet_continuousAt
    (fullRescaledMetric_contDiff reference difference hreference hdifference).continuous.continuousAt
    hfirst.continuous.continuousAt hsecond.continuous.continuousAt
    (htensor.comp gaussianJetPoint_contDiff).continuous.continuousAt
    htensorFirst.continuous.continuousAt hdet

def fullOneSideMargin (g u : TensorField) (p : SurfacePoint) : ℝ :=
  energyDensity g (fullInverseTraceReversal g u) (leafInclusion 0 p) -
    Real.sqrt (momentumNormSq g (fullInverseTraceReversal g u) (leafInclusion 0 p))

theorem fullEndpointMargin_reference (reference difference tensor : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (htensor : ContDiff ℝ ∞ tensor)
    (hsymmetric : ∀ point, (reference point).IsSymm)
    (rescaledTime : ℝ) (point : SurfacePoint) (hdet : (reference (leafInclusion 0 point)).det ≠ 0) :
    fullEndpointMargin reference difference tensor (0, rescaledTime, 0, point) =
      fullOneSideMargin reference tensor point := by
  obtain ⟨hvalue, hfirst, hsecond⟩ := fullRescaledMetricJets_reference_endpoint reference difference rescaledTime point
  unfold fullEndpointMargin
  rw [hvalue, funext hfirst, funext (fun first => funext (hsecond first))]
  simp only [gaussianJetPoint, zero_mul]
  unfold fullOneSideMargin
  exact fullRegularMarginJet_actual reference tensor (leafInclusion 0 point)
    hreference.contDiffAt htensor.contDiffAt hdet hsymmetric

theorem fullEndpointMargin_joined (reference difference joined tensor : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (hjoined : ContDiff ℝ ∞ joined) (htensor : ContDiff ℝ ∞ tensor)
    (hequality : ∀ point : SpatialPoint, joined point = reference point + (point 0) • difference point)
    (hsymmetric : ∀ point, (joined point).IsSymm)
    (rescaledTime : ℝ) (point : SurfacePoint) (hdet : (joined (leafInclusion 0 point)).det ≠ 0) :
    fullEndpointMargin reference difference tensor (0, rescaledTime, 1, point) =
      fullOneSideMargin joined tensor point := by
  obtain ⟨hvalue, hfirst, hsecond⟩ := fullRescaledMetricJets_joined_endpoint reference difference joined
    hreference hdifference hjoined hequality rescaledTime point
  unfold fullEndpointMargin
  rw [hvalue, funext hfirst, funext (fun first => funext (hsecond first))]
  simp only [gaussianJetPoint, zero_mul]
  unfold fullOneSideMargin
  exact fullRegularMarginJet_actual joined tensor (leafInclusion 0 point)
    hjoined.contDiffAt htensor.contDiffAt hdet hsymmetric

theorem fullRescaledRegularMargin_reference_region
    (reference difference tensor tensorDifference : TensorField)
    (left right inverseScale rescaledTime cutoffDerivative : ℝ) (point : SurfacePoint)
    (horder : left < right) (htime : right ≤ rescaledTime) :
    fullRescaledRegularMargin reference difference tensor tensorDifference left right
      (inverseScale, rescaledTime, cutoffDerivative, point) =
      fullEndpointMargin reference difference tensor (inverseScale, rescaledTime, cutoffDerivative, point) := by
  have hcutoff := CollarConstraint.gaussianMomentumCutoff_eq_zero horder htime
  have hderivative := gaussianMomentumCutoff_deriv_zero_of_ge horder htime
  unfold fullRescaledRegularMargin fullEndpointMargin fullRegularMarginJet
  simp only [fullCovectorNormSquare, fullRescaledMomentumVector, fullDivergenceFromPrincipal,
    gaussianRescaledMomentum, fullRescaledMomentumPrincipal,
    fullRescaledMomentumFirst, hcutoff, hderivative, zero_smul, mul_zero, zero_mul,
    add_zero, sub_zero, fullTensorDivergenceJet_eq_principal]

theorem fullRescaledRegularMargin_joined_region
    (reference difference tensor tensorDifference : TensorField)
    (htensor : ContDiff ℝ ∞ tensor) (hdifference : ContDiff ℝ ∞ tensorDifference)
    (left right inverseScale rescaledTime cutoffDerivative : ℝ) (point : SurfacePoint)
    (horder : left < right) (htime : rescaledTime ≤ left) :
    fullRescaledRegularMargin reference difference tensor tensorDifference left right
      (inverseScale, rescaledTime, cutoffDerivative, point) =
      fullEndpointMargin reference difference (fun other => tensor other + tensorDifference other)
        (inverseScale, rescaledTime, cutoffDerivative, point) := by
  have hcutoff := CollarConstraint.gaussianMomentumCutoff_eq_one horder htime
  have hderivative := gaussianMomentumCutoff_deriv_zero_of_le horder htime
  have hpartial (direction : SpatialIndex) (other : SpatialPoint) :
      tensorPartialDerivative direction (fun value => tensor value + tensorDifference value) other =
        tensorPartialDerivative direction tensor other + tensorPartialDerivative direction tensorDifference other :=
    full_tensorPartial_add tensor tensorDifference (htensor.differentiable (by simp))
      (hdifference.differentiable (by simp)) other direction
  unfold fullRescaledRegularMargin fullEndpointMargin fullRegularMarginJet
  simp only [fullCovectorNormSquare, fullRescaledMomentumVector, fullDivergenceFromPrincipal,
    gaussianRescaledMomentum, fullRescaledMomentumPrincipal,
    fullRescaledMomentumFirst, hcutoff, hderivative, one_smul, mul_zero, zero_mul,
    add_zero, sub_zero, hpartial, fullTensorDivergenceJet_eq_principal]

private theorem endpoint_neighborhood
    (v : ℝ × ℝ × ℝ × SurfacePoint → ℝ) (f : SurfacePoint → ℝ)
    (points : Set SurfacePoint) (hpoints : IsCompact points)
    (gap : ℝ) (hgap : 0 < gap) (c : ℝ)
    (hc : ∀ t : ℝ, ∀ p ∈ points, ContinuousAt v (0,t,c,p))
    (heq : ∀ t : ℝ, ∀ p ∈ points, v (0,t,c,p) = f p)
    (hl : ∀ p ∈ points, gap ≤ f p) :
    ∃ R : ℝ, 0 < R ∧ ∀ a t b : ℝ, |a| < R → t ∈ Icc (0:ℝ) 1 →
      ∀ p ∈ points, |b - c| < R → gap / 2 < v (a,t,b,p) := by
  let : CompactSpace points := isCompact_iff_compactSpace.mp hpoints
  let X : Type := ↥(Icc (0 : ℝ) 1) × ↥points
  let parameter : (ℝ × ℝ) × X → ℝ × ℝ × ℝ × SurfacePoint :=
    fun pair => (pair.1.1, pair.2.1.val, pair.1.2, pair.2.2.val)
  have hparameter : Continuous parameter := by
    dsimp only [parameter, X]
    exact continuous_fst.fst.prodMk ((continuous_subtype_val.comp continuous_snd.fst).prodMk
      (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd.snd)))
  let φ := v ∘ parameter
  have hφ (p : X) : ContinuousAt φ ((0,c),p) :=
    (hc p.1.val p.2.val p.2.property).comp (f := parameter) (x := ((0,c),p)) hparameter.continuousAt
  have hlow (p : X) : gap / 2 < φ ((0,c),p) := by
    change gap / 2 < v (0,p.1.val,c,p.2.val)
    rw [heq _ _ p.2.property]
    exact (half_lt_self hgap).trans_le (hl p.2.val p.2.property)
  obtain ⟨r,hr,h⟩ := CollarConstraint.compact_continuous_value_lower_near φ (0,c) hφ _ hlow
  refine ⟨r,hr,?_⟩
  intro a t b ha ht p hp hb
  refine h (a,b) ?_ (⟨t,ht⟩,⟨p,hp⟩)
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨by simpa only [sub_zero] using ha,hb⟩

private theorem endpoint_slice_continuous (reference difference tensor : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (htensor : ContDiff ℝ ∞ tensor) (points : Set SurfacePoint)
    (hdet : ∀ p ∈ points, (reference (leafInclusion 0 p)).det ≠ 0) (c : ℝ) :
    ∀ t : ℝ, ∀ p ∈ points, ContinuousAt (fullEndpointMargin reference difference tensor) (0,t,c,p) := by
  intro t p hp
  refine fullEndpointMargin_continuousAt _ _ _ hreference hdifference htensor _ ?_
  simpa only [fullRescaledMetric, gaussianJetPoint, zero_mul, zero_smul, add_zero] using hdet p hp

private theorem simultaneous_endpoints (v w : ℝ × ℝ × ℝ × SurfacePoint → ℝ)
    (pts : Set SurfacePoint) (gap : ℝ)
    (h₁ : ∃ R : ℝ, 0 < R ∧ ∀ a t b : ℝ, |a| < R → t ∈ Icc (0:ℝ) 1 →
      ∀ p ∈ pts, |b - 0| < R → gap / 2 < v (a,t,b,p))
    (h₂ : ∃ R : ℝ, 0 < R ∧ ∀ a t b : ℝ, |a| < R → t ∈ Icc (0:ℝ) 1 →
      ∀ p ∈ pts, |b - 1| < R → gap / 2 < w (a,t,b,p)) :
    ∃ R : ℝ, 0 < R ∧ ∀ a t b : ℝ, |a| < R → t ∈ Icc (0:ℝ) 1 →
      ∀ p ∈ pts, (|b| < R → gap / 2 < v (a,t,b,p)) ∧
        (|b - 1| < R → gap / 2 < w (a,t,b,p)) := by
  obtain ⟨r,hr,h⟩ := h₁
  obtain ⟨s,hs,j⟩ := h₂
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro a t b ha ht p hp
  exact ⟨fun hb => h a t b (lt_min_iff.mp ha).1 ht p hp (by simpa only [sub_zero] using (lt_min_iff.mp hb).1),
    fun hb => j a t b (lt_min_iff.mp ha).2 ht p hp (lt_min_iff.mp hb).2⟩

theorem exists_full_endpoint_margin_control
    (reference difference joined tensor tensorDifference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (hjoined : ContDiff ℝ ∞ joined) (htensor : ContDiff ℝ ∞ tensor)
    (htensorDifference : ContDiff ℝ ∞ tensorDifference)
    (hequality : ∀ point : SpatialPoint, joined point = reference point + (point 0) • difference point)
    (hreferenceSymmetric : ∀ point, (reference point).IsSymm)
    (hjoinedSymmetric : ∀ point, (joined point).IsSymm)
    (points : Set SurfacePoint) (hpoints : IsCompact points)
    (hdet : ∀ point ∈ points, (reference (leafInclusion 0 point)).det ≠ 0)
    (gap : ℝ) (hgap : 0 < gap)
    (hreferenceMargin : ∀ point ∈ points,
      gap ≤ fullOneSideMargin reference tensor point)
    (hjoinedMargin : ∀ point ∈ points,
      gap ≤ fullOneSideMargin joined (fun other => tensor other + tensorDifference other) point) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ inverseScale rescaledTime cutoffDerivative : ℝ,
      |inverseScale| < radius → rescaledTime ∈ Icc (0 : ℝ) 1 → ∀ point ∈ points,
      (|cutoffDerivative| < radius → gap / 2 <
        fullEndpointMargin reference difference tensor (inverseScale, rescaledTime, cutoffDerivative, point)) ∧
      (|cutoffDerivative - 1| < radius → gap / 2 <
        fullEndpointMargin reference difference (fun other => tensor other + tensorDifference other)
          (inverseScale, rescaledTime, cutoffDerivative, point)) := by
  have hjoinedDet (p : SurfacePoint) (hp : p ∈ points) : (joined (leafInclusion 0 p)).det ≠ 0 := by
    have he := hequality (leafInclusion 0 p)
    rw [show joined (leafInclusion 0 p) = reference (leafInclusion 0 p) by
      simpa only [leafInclusion_zero, zero_smul, add_zero] using he]
    exact hdet p hp
  exact simultaneous_endpoints (fullEndpointMargin reference difference tensor)
    (fullEndpointMargin reference difference (fun other => tensor other + tensorDifference other))
    points gap
    (endpoint_neighborhood (fullEndpointMargin reference difference tensor)
      (fullOneSideMargin reference tensor) points hpoints gap hgap 0
      (endpoint_slice_continuous _ _ _ hreference hdifference htensor _ hdet 0)
      (fun t p hp => fullEndpointMargin_reference reference difference tensor hreference htensor
      hreferenceSymmetric t p (hdet p hp)) hreferenceMargin)
    (endpoint_neighborhood (fullEndpointMargin reference difference (fun other => tensor other + tensorDifference other))
      (fullOneSideMargin joined (fun other => tensor other + tensorDifference other)) points hpoints gap hgap 1
      (endpoint_slice_continuous reference difference (fun other => tensor other + tensorDifference other)
      hreference hdifference (htensor.add htensorDifference) _ hdet 1)
      (fun t p hp => fullEndpointMargin_joined reference difference joined
      (fun other => tensor other + tensorDifference other) hreference hdifference hjoined
      (htensor.add htensorDifference) hequality hjoinedSymmetric t p (hjoinedDet p hp)) hjoinedMargin)

end

end JSPPenrose.CollarCoordinates
