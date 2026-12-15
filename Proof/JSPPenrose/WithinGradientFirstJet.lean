module

public import JSPPenrose.JointFluxHolder
public import JSPPenrose.WithinFiniteJetCalculus

/-! Identifying the first jet with the gradient all the way to the flat face. -/
@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose
noncomputable section
open Filter Metric Set NeumannReflection VectorWeakChain
open scoped ContDiff Topology RealInnerProductSpace
namespace FiniteJetCalculus

theorem firstJetGradient_withinJetOf (normal : SpatialIndex)
    (scalar : SpatialPoint → ℝ) (point : SpatialPoint) :
    firstJetGradient (withinJetOf normal 1 scalar point) =
      gradientWithin scalar (closedUpperHalfSpace normal) point := by
  ext direction
  change withinWordPartial normal 1 (fun _ => direction) scalar point =
    gradientWithin scalar (closedUpperHalfSpace normal) point direction
  rw [withinWordPartial_one]
  exact (gradientWithin_coordinate_apply normal scalar point direction).symm

theorem firstJetGradient_withinJetOf_eq_gradient (normal : SpatialIndex)
    (scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ closedUpperHalfSpace normal)
    (hscalar : DifferentiableAt ℝ scalar point) :
    firstJetGradient (withinJetOf normal 1 scalar point) = gradient scalar point := by
  rw [firstJetGradient_withinJetOf]
  ext direction
  rw [gradientWithin_coordinate_apply, withinPartial,
    fderivWithin_eq_fderiv (uniqueDiffOn_closedUpperHalfSpace normal point hpoint) hscalar]
  simpa only [partialDerivative, spatialDirection] using
    (gradient_coordinate_apply scalar point direction).symm

end FiniteJetCalculus

end
end JSPPenrose
