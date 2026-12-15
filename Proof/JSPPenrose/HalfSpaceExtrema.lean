module

public import JSPPenrose.BoundaryModel
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
At an extremum on the model half-space, a scalar derivative vanishes
on the boundary tangent plane. A zero derivative along any strictly
inward vector then forces the entire derivative to vanish.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryModel

noncomputable section

open Filter Manifold Set
open scoped Topology

theorem inward_mem_posTangentConeAt {point vector : SpatialPoint}
    (hpoint : point ∈ range (𝓡∂ 3)) (hvector : 0 ≤ vector 0) :
    vector ∈ posTangentConeAt (range (𝓡∂ 3)) point := by
  have hrange : range (𝓡∂ 3) = {other : SpatialPoint | 0 ≤ other 0} :=
    range_euclideanHalfSpace 3
  have hheight : 0 ≤ point 0 := by
    rwa [hrange] at hpoint
  apply mem_posTangentConeAt_of_frequently_mem
  have hpositive : ∀ᶠ parameter : ℝ in 𝓝[>] 0, 0 < parameter := self_mem_nhdsWithin
  apply (hpositive.mono ?_).frequently
  intro parameter hparameter
  rw [hrange]
  change 0 ≤ point 0 + parameter * vector 0
  exact add_nonneg hheight (mul_nonneg hparameter.le hvector)

theorem tangent_derivative_eq_zero {function : SpatialPoint → ℝ}
    {point : SpatialPoint} {derivative : SpatialPoint →L[ℝ] ℝ}
    (hpoint : point ∈ range (𝓡∂ 3))
    (hdifferentiable : HasFDerivWithinAt function derivative (range (𝓡∂ 3)) point)
    (hmaximum : IsLocalMaxOn function (range (𝓡∂ 3)) point)
    {vector : SpatialPoint} (hvector : vector 0 = 0) : derivative vector = 0 := by
  apply hmaximum.hasFDerivWithinAt_eq_zero hdifferentiable
  · exact inward_mem_posTangentConeAt hpoint (by rw [hvector])
  · exact inward_mem_posTangentConeAt hpoint (by simp [hvector])

theorem derivative_eq_height_mul {function : SpatialPoint → ℝ}
    {point : SpatialPoint} {derivative : SpatialPoint →L[ℝ] ℝ}
    (hpoint : point ∈ range (𝓡∂ 3))
    (hdifferentiable : HasFDerivWithinAt function derivative (range (𝓡∂ 3)) point)
    (hmaximum : IsLocalMaxOn function (range (𝓡∂ 3)) point)
    (vector : SpatialPoint) :
    derivative vector = vector 0 * derivative (spatialDirection 0) := by
  have hheight : (vector - vector 0 • spatialDirection 0) 0 = 0 := by
    simp [spatialDirection]
  have htangent := tangent_derivative_eq_zero hpoint hdifferentiable hmaximum hheight
  rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at htangent

theorem derivative_eq_zero_of_neumann_maximum {function : SpatialPoint → ℝ}
    {point : SpatialPoint} {derivative : SpatialPoint →L[ℝ] ℝ}
    (hpoint : point ∈ range (𝓡∂ 3))
    (hdifferentiable : HasFDerivWithinAt function derivative (range (𝓡∂ 3)) point)
    (hmaximum : IsLocalMaxOn function (range (𝓡∂ 3)) point)
    {normal : SpatialPoint} (hinward : 0 < normal 0)
    (hneumann : derivative normal = 0) : derivative = 0 := by
  have hnormal := derivative_eq_height_mul hpoint hdifferentiable hmaximum normal
  rw [hneumann] at hnormal
  have hheight : derivative (spatialDirection 0) = 0 :=
    (mul_eq_zero.mp hnormal.symm).resolve_left hinward.ne'
  ext vector
  rw [derivative_eq_height_mul hpoint hdifferentiable hmaximum vector, hheight, mul_zero]
  rfl

end

end JSPPenrose.BoundaryModel
