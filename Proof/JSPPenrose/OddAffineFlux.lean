module
public import JSPPenrose.HalfSpaceWeakQuotient

public import JSPPenrose.ReflectedCenteredOscillation
public import JSPPenrose.DirichletReflectedVectorL2

/-! Measurability and exact linear-flux identities for odd reflection. -/

@[expose] public section

namespace JSPPenrose.ViscousJangReflection

noncomputable section
set_option maxHeartbeats 1800000

open Filter MeasureTheory Metric Set NeumannReflection
open scoped Topology RealInnerProductSpace

theorem conjugateCoefficient_continuous (normal : SpatialIndex) :
    Continuous (conjugateCoefficient normal) := by
  exact continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

theorem reflectedCoefficient_measurable
    (normal : SpatialIndex) (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : Measurable coefficient) :
    Measurable (reflectedCoefficient normal coefficient) := by
  apply Measurable.ite
    (measurableSet_le measurable_const (EuclideanSpace.proj normal).continuous.measurable)
    hcoefficient
  exact (conjugateCoefficient_continuous normal).measurable.comp
    (hcoefficient.comp (reflection normal).continuous.measurable)

theorem oddVector_measurable (normal : SpatialIndex) (field : SpatialPoint → SpatialPoint)
    (hfield : Measurable field) : Measurable (oddVector normal field) := by
  apply Measurable.ite
    (measurableSet_le measurable_const (EuclideanSpace.proj normal).continuous.measurable)
    hfield
  exact ((reflection normal).continuous.measurable.comp
    (hfield.comp (reflection normal).continuous.measurable)).neg

theorem oddVector_linear_flux
    (normal : SpatialIndex) (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (derivative drift : SpatialPoint → SpatialPoint) (point : SpatialPoint) :
    oddVector normal (fun other => coefficient other (derivative other) + drift other) point =
      reflectedCoefficient normal coefficient point (oddVector normal derivative point) +
        oddVector normal drift point := by
  by_cases hpoint : 0 ≤ point normal
  · simp only [oddVector, reflectedCoefficient, if_pos hpoint]
  · simp only [oddVector, reflectedCoefficient, if_neg hpoint, conjugateCoefficient_apply,
      map_neg, reflection_involutive, map_add, neg_add_rev, add_comm]

theorem oddVector_eq_signed_components
    (normal : SpatialIndex) (field : SpatialPoint → SpatialPoint) (point : SpatialPoint) :
    oddVector normal field point = WithLp.toLp 2 (fun row =>
      signedExtension normal (-reflectionSign normal row) (fun other => field other row) point) := by
  ext row
  exact oddVector_apply normal field point row

theorem signedExtension_congr_ae_on_centered_ball
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius sign : ℝ)
    {first second : SpatialPoint → ℝ}
    (hequal : first =ᵐ[volume.restrict (ball base radius)] second) :
    signedExtension normal sign first =ᵐ[volume.restrict (ball base radius)]
      signedExtension normal sign second := by
  have hpreimage : reflection normal ⁻¹' ball base radius = ball base radius := by
    ext point
    simp only [mem_preimage, mem_ball, reflection_dist_center normal base hbase]
  have hmeasure : MeasurePreserving (reflection normal) (volume.restrict (ball base radius))
      (volume.restrict (ball base radius)) := by
    have h := (reflection normal).measurePreserving.restrict_preimage
      (s := ball base radius) isOpen_ball.measurableSet
    rwa [hpreimage] at h
  filter_upwards [hequal, hmeasure.quasiMeasurePreserving.ae_eq_comp hequal]
    with point hpoint hreflected
  by_cases hnormal : 0 ≤ point normal
  · simpa only [signedExtension_of_nonneg normal sign _ hnormal] using hpoint
  · simp only [signedExtension_of_neg normal sign _ (lt_of_not_ge hnormal)]
    exact congrArg (fun value : ℝ => sign * value) hreflected

theorem oddVector_indicator_bound
    (normal : SpatialIndex) (region : Set SpatialPoint) (field : SpatialPoint → SpatialPoint)
    (bound : ℝ) (hbound : 0 ≤ bound) (hfield : ∀ point ∈ region, ‖field point‖ ≤ bound)
    (point : SpatialPoint) :
    ‖oddVector normal (region.indicator field) point‖ ≤ bound := by
  have hindicator (other : SpatialPoint) : ‖region.indicator field other‖ ≤ bound := by
    by_cases hother : other ∈ region
    · simpa only [indicator_of_mem hother] using hfield other hother
    · simpa only [indicator_of_notMem hother, norm_zero] using hbound
  by_cases hpoint : 0 ≤ point normal
  · simpa only [oddVector, if_pos hpoint] using hindicator point
  · simpa only [oddVector, if_neg hpoint, norm_neg, (reflection normal).norm_map] using
      hindicator (reflection normal point)

end

end JSPPenrose.ViscousJangReflection
