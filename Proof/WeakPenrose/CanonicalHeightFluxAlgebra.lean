module

public import JSPPenrose.CoordinateConstraints
import Mathlib.Tactic.Ring

@[expose] public section

namespace JSPPenrose.ClosedFloorEstimates

open scoped BigOperators

private theorem axial_hessian_action_in_coordinates
    (inverse hessian : SpatialIndex → SpatialIndex → ℝ)
    (gradient : SpatialIndex → ℝ) (projection : ℝ) (column : SpatialIndex)
    (hsymmetric : ∀ i j, hessian i j = hessian j i) :
    (∑ i, (inverse i column - projection * gradient i * gradient column) *
      (∑ j, gradient j * hessian i j)) =
      (∑ i, ∑ j, gradient i * hessian i j * inverse j column) -
        projection * (∑ i, ∑ j, gradient i * gradient j * hessian i j) * gradient column := by
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymmetric j i]
    ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The coordinate axial flux splits into the principal height flux,
the Bochner flux, the first trace flux, and the tensor drift. -/
theorem axial_height_flux_decomposition_in_coordinates
    (inverse hessian : SpatialIndex → SpatialIndex → ℝ)
    (gradient dvalue dheight drift : SpatialIndex → ℝ)
    (density weight response projection slopeSquared driftFactor trace : ℝ)
    (hsymmetric : ∀ i j, hessian i j = hessian j i)
    (hderivative : ∀ i, 4 * dvalue i = response * dheight i +
      slopeSquared * ∑ j, gradient j * hessian i j)
    (column : SpatialIndex) :
    let axial := fun i j => inverse i j - projection * gradient i * gradient j
    let bochner := (∑ i, ∑ j, gradient i * hessian i j * inverse j column) - trace * gradient column
    let firstTrace := trace - projection * ∑ i, ∑ j, gradient i * gradient j * hessian i j
    density * weight * (∑ i, axial i column * (4 * dvalue i + driftFactor * drift i)) =
      (∑ i, density * weight * response * axial i column * dheight i) +
        (density * (weight * slopeSquared) * bochner +
          (density * (weight * slopeSquared) * firstTrace * gradient column +
            density * weight * driftFactor * ∑ i, axial i column * drift i)) := by
  dsimp only
  let axial := fun i j => inverse i j - projection * gradient i * gradient j
  have hsplit :
      (∑ i, axial i column * (4 * dvalue i + driftFactor * drift i)) =
        response * (∑ i, axial i column * dheight i) +
          slopeSquared * (∑ i, axial i column * (∑ j, gradient j * hessian i j)) +
          driftFactor * ∑ i, axial i column * drift i := by
    simp only [hderivative, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  change density * weight * (∑ i, axial i column * (4 * dvalue i + driftFactor * drift i)) = _
  rw [hsplit, show (∑ i, axial i column * (∑ j, gradient j * hessian i j)) = _ from
    axial_hessian_action_in_coordinates inverse hessian gradient projection column hsymmetric]
  have hprincipal : (∑ i, density * weight * response * axial i column * dheight i) =
      density * weight * response * (∑ i, axial i column * dheight i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  change _ = (∑ i, density * weight * response * axial i column * dheight i) + _
  rw [hprincipal]
  ring

end JSPPenrose.ClosedFloorEstimates
