import JSPPenrose.FullMetricLocalMomentum

/-! Partial derivatives depend only on the tensor germ. -/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Elementwise

theorem full_tensorPartial_congr {first second : TensorField} {point : SpatialPoint}
    (hequal : first =ᶠ[𝓝 point] second) (direction : SpatialIndex) :
    tensorPartialDerivative direction first point = tensorPartialDerivative direction second point := by
  ext row column
  apply partialDerivative_congr _ direction
  filter_upwards [hequal] with other hother
  exact congrArg (fun matrix : CovariantTensor => matrix row column) hother

end

end JSPPenrose.CollarCoordinates
