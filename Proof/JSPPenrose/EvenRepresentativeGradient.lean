module

public import JSPPenrose.NeumannWeakGradientAtCenter
public import EllipticPdes.Sobolev.Graph
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
A continuous representative of an almost-everywhere even scalar is
pointwise even on its reflection-invariant ball. Its actual derivative
and Euclidean gradient satisfy reflection covariance when it is C1.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff RealInnerProductSpace

namespace JSPPenrose.NeumannReflection

variable {dimension : ℕ}

theorem evenExtension_reflection_eq (normal : Fin dimension)
    (function : CoordinateSpace dimension → ℝ) (point : CoordinateSpace dimension) :
    evenExtension normal function (reflection normal point) =
      evenExtension normal function point := by
  by_cases hzero : point normal = 0
  · rw [reflection_fix_of_normal_zero normal point hzero]
  · rcases lt_or_gt_of_ne hzero with hnegative | hpositive
    · have hreflected : 0 ≤ (reflection normal point) normal := by
        rw [reflection_apply_normal]
        exact (neg_pos.mpr hnegative).le
      simp only [evenExtension, signedExtension_of_nonneg normal 1 _ hreflected,
        signedExtension_of_neg normal 1 _ hnegative, one_mul]
    · have hreflected : (reflection normal point) normal < 0 := by
        rw [reflection_apply_normal]
        exact neg_lt_zero.mpr hpositive
      simp only [evenExtension, signedExtension_of_neg normal 1 _ hreflected,
        signedExtension_of_nonneg normal 1 _ hpositive.le, reflection_involutive, one_mul]

theorem eqOn_comp_reflection_of_ae_even
    (normal : Fin dimension) (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (radius : ℝ) (representative raw : CoordinateSpace dimension → ℝ)
    (hcontinuous : ContinuousOn representative (ball base radius))
    (hvalue : representative =ᵐ[volume.restrict (ball base radius)] evenExtension normal raw) :
    EqOn (representative ∘ reflection normal) representative (ball base radius) := by
  have hmaps : MapsTo (reflection normal) (ball base radius) (ball base radius) := by
    intro point hpoint
    simpa only [mem_ball, reflection_dist_center normal base hbase] using hpoint
  have hpreimage : reflection normal ⁻¹' ball base radius = ball base radius := by
    ext point
    simp only [mem_preimage, mem_ball, reflection_dist_center normal base hbase]
  have hmeasure : MeasurePreserving (reflection normal) (volume.restrict (ball base radius))
      (volume.restrict (ball base radius)) := by
    have h := (reflection normal).measurePreserving.restrict_preimage
      (s := ball base radius) isOpen_ball.measurableSet
    rwa [hpreimage] at h
  have heven : representative ∘ reflection normal
      =ᵐ[volume.restrict (ball base radius)] representative := by
    filter_upwards [hvalue, hmeasure.quasiMeasurePreserving.ae_eq_comp hvalue]
      with point hpoint hreflected
    change representative (reflection normal point) =
      evenExtension normal raw (reflection normal point) at hreflected
    change representative (reflection normal point) = representative point
    rw [hreflected, hpoint, evenExtension_reflection_eq]
  exact Measure.eqOn_open_of_ae_eq heven isOpen_ball
    (hcontinuous.comp (reflection normal).continuous.continuousOn hmaps) hcontinuous

theorem fderiv_comp_reflection_of_ae_even
    (normal : Fin dimension) (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (radius : ℝ) (representative raw : CoordinateSpace dimension → ℝ)
    (hC1 : ContDiffOn ℝ 1 representative (ball base radius))
    (hvalue : representative =ᵐ[volume.restrict (ball base radius)] evenExtension normal raw)
    {point : CoordinateSpace dimension} (hpoint : point ∈ ball base radius) :
    (fderiv ℝ representative (reflection normal point)).comp
      (reflection normal).toContinuousLinearEquiv.toContinuousLinearMap =
        fderiv ℝ representative point := by
  have hreflected : reflection normal point ∈ ball base radius := by
    simpa only [mem_ball, reflection_dist_center normal base hbase] using hpoint
  have houter : HasFDerivAt representative
      (fderiv ℝ representative (reflection normal point)) (reflection normal point) :=
    ((hC1 (reflection normal point) hreflected).contDiffAt
      (isOpen_ball.mem_nhds hreflected)).differentiableAt (by simp) |>.hasFDerivAt
  have hchain := houter.comp point (reflection normal).toContinuousLinearEquiv.hasFDerivAt
  have heven := eqOn_comp_reflection_of_ae_even normal base hbase radius representative raw
    hC1.continuousOn hvalue
  have hgerm : representative ∘ reflection normal =ᶠ[𝓝 point] representative := by
    filter_upwards [isOpen_ball.mem_nhds hpoint] with other hother
    exact heven hother
  exact hchain.fderiv.symm.trans hgerm.fderiv_eq

theorem gradient_reflection_of_ae_even
    (normal : Fin dimension) (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (radius : ℝ) (representative raw : CoordinateSpace dimension → ℝ)
    (hC1 : ContDiffOn ℝ 1 representative (ball base radius))
    (hvalue : representative =ᵐ[volume.restrict (ball base radius)] evenExtension normal raw)
    {point : CoordinateSpace dimension} (hpoint : point ∈ ball base radius) :
    gradient representative (reflection normal point) =
      reflection normal (gradient representative point) := by
  have hderivative := fderiv_comp_reflection_of_ae_even normal base hbase radius
    representative raw hC1 hvalue hpoint
  have hevaluation (vector : CoordinateSpace dimension) :
      fderiv ℝ representative (reflection normal point) vector =
        fderiv ℝ representative point (reflection normal vector) := by
    have h := congrArg (fun derivative : CoordinateSpace dimension →L[ℝ] ℝ =>
      derivative (reflection normal vector)) hderivative
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, reflection_involutive] using h
  apply ext_inner_left ℝ
  intro vector
  calc
    inner ℝ vector (gradient representative (reflection normal point)) =
        fderiv ℝ representative (reflection normal point) vector :=
      EllipticPdes.inner_gradient_right representative (reflection normal point) vector
    _ = fderiv ℝ representative point (reflection normal vector) := hevaluation vector
    _ = inner ℝ (reflection normal vector) (gradient representative point) :=
      (EllipticPdes.inner_gradient_right representative point (reflection normal vector)).symm
    _ = inner ℝ vector (reflection normal (gradient representative point)) := by
      simpa only [reflection_involutive] using
        (reflection normal).inner_map_map vector (reflection normal (gradient representative point))

end JSPPenrose.NeumannReflection
