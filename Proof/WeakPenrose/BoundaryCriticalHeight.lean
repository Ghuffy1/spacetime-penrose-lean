module

public import WeakPenrose.CoupledFiniteUpperHeight
public import JSPPenrose.CoordinateConstraints
public import JSPPenrose.ReflectedTangentialCoefficient

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ClosedFloorEstimates

noncomputable section

open CoupledWarp Filter Metric NeumannReflection Set
open scoped BigOperators ContDiff Topology

/-- At a minimum on the flat face, a zero normal derivative forces the
entire within derivative to vanish. -/
theorem derivative_zero_at_flat_face_minimum
    (normal : SpatialIndex) {height : SpatialPoint → ℝ} {contact : SpatialPoint}
    (hface : contact normal = 0)
    {derivative : SpatialPoint →L[ℝ] ℝ}
    (hminimum : IsLocalMinOn height (closedUpperHalfSpace normal) contact)
    (hdifferentiable : HasFDerivWithinAt height derivative (closedUpperHalfSpace normal) contact)
    (hnormal : derivative (spatialDirection normal) = 0) :
    derivative = 0 := by
  have htangent (direction : SpatialPoint) (hzero : direction normal = 0) :
      direction ∈ posTangentConeAt (closedUpperHalfSpace normal) contact := by
    apply mem_posTangentConeAt_of_frequently_mem
    have ht : ∀ᶠ time : ℝ in 𝓝[>] 0, 0 < time := self_mem_nhdsWithin
    apply (ht.mono ?_).frequently
    intro time _
    change 0 ≤ (contact + time • direction) normal
    simp only [PiLp.add_apply, PiLp.smul_apply, hface, hzero, smul_zero, add_zero, le_refl]
  have haxis (index : SpatialIndex) : derivative (spatialDirection index) = 0 := by
    by_cases heq : index = normal
    · simpa only [heq] using hnormal
    have hzero : spatialDirection index normal = 0 := by
      simp only [spatialDirection, PiLp.single_apply, ite_eq_right (Ne.symm heq)]
    have hnegative : (-spatialDirection index) normal = 0 := by
      rw [PiLp.neg_apply, hzero, neg_zero]
    have hpositiveDerivative := hminimum.hasFDerivWithinAt_nonneg hdifferentiable
      (htangent (spatialDirection index) hzero)
    have hnegativeDerivative := hminimum.hasFDerivWithinAt_nonneg hdifferentiable
      (htangent (-spatialDirection index) hnegative)
    rw [map_neg] at hnegativeDerivative
    linarith only [hpositiveDerivative, hnegativeDerivative]
  apply ContinuousLinearMap.ext
  intro vector
  have hsum : (∑ index : SpatialIndex, vector index • spatialDirection index) = vector := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, spatialDirection] using
      (EuclideanSpace.basisFun SpatialIndex ℝ).sum_repr vector
  calc
    derivative vector = derivative (∑ index : SpatialIndex, vector index • spatialDirection index) :=
      congrArg derivative hsum.symm
    _ = 0 := by simp only [map_sum, map_smul, haxis, smul_zero, Finset.sum_const_zero]

/-- The normal derivatives of the prescribed value and squared slope
give the zero within derivative required by tangent-ball comparison. -/
theorem implicit_height_critical_at_flat_face
    (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ time, 0 < lapse time) (hmonotone : Monotone lapse)
    (normal : SpatialIndex) (height value normSq : SpatialPoint → ℝ)
    {contact : SpatialPoint} (hface : contact normal = 0)
    (hminimum : IsLocalMinOn height (closedUpperHalfSpace normal) contact)
    (hvalue : DifferentiableWithinAt ℝ value (closedUpperHalfSpace normal) contact)
    (hnormSq : DifferentiableWithinAt ℝ normSq (closedUpperHalfSpace normal) contact)
    (hnonnegative : ∀ᶠ point in 𝓝[closedUpperHalfSpace normal] contact, 0 ≤ normSq point)
    (hequation : ∀ᶠ point in 𝓝[closedUpperHalfSpace normal] contact,
      heightResidual lapse (normSq point) (height point) = value point)
    (hvalueNormal : fderivWithin ℝ value (closedUpperHalfSpace normal) contact (spatialDirection normal) = 0)
    (hnormNormal : fderivWithin ℝ normSq (closedUpperHalfSpace normal) contact (spatialDirection normal) = 0) :
    HasFDerivWithinAt height (0 : SpatialPoint →L[ℝ] ℝ) (closedUpperHalfSpace normal) contact := by
  have hp : contact ∈ closedUpperHalfSpace normal := by
    change 0 ≤ contact normal
    rw [hface]
  have h := hasFDerivWithinAt_height_of_normSquare_equation lapse hlapse hpositive hmonotone
    height value normSq hp hvalue hnormSq hnonnegative hequation
  have hzero := derivative_zero_at_flat_face_minimum normal hface hminimum h (by
    simp only [smul_apply, sub_apply, hvalueNormal, hnormNormal, smul_zero, sub_zero])
  rwa [hzero] at h

/-- A within derivative on the closed coordinate half-space restricts to
the closed tangent ball used in the floor barrier. -/
theorem closed_tangent_ball_subset_closedUpperHalfSpace (normal : SpatialIndex)
    {center : SpatialPoint} {radius : ℝ} (hcenter : center normal = radius) :
    closedBall center radius ⊆ closedUpperHalfSpace normal := by
  intro point hp
  change 0 ≤ point normal
  have hdist : ‖point - center‖ ≤ radius := by
    simpa only [mem_closedBall, dist_eq_norm] using hp
  have hcoordinate : |point normal - center normal| ≤ ‖point - center‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (point - center) normal
  have h := (neg_le_abs (point normal - center normal)).trans (hcoordinate.trans hdist)
  linarith only [h, hcenter]

end

end JSPPenrose.ClosedFloorEstimates
