import JSPPenrose.ExteriorRegularComposition
import JSPPenrose.ExteriorSmallProducts
import JSPPenrose.RadialTest

/-! The leading outward current is four times the radial derivative of the second field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {D : Parameters} {U : Fields} {q : ℝ}

theorem RegularEnd.flux_component (h : RegularEnd U D q) (i : SpatialIndex) :
    EndSmall (q+(q+1)) (fun x => coordinateFlux (D.B U) U.z x i - 4 * grad U.z x i) := by
  let T := fun x => D.B U x - (4:ℝ) • (1:CovariantTensor)
  have hs (j) : EndSmall (q+(q+1)) (fun x => T x i j * grad U.z x j) :=
    ((h.coefficient.row i).component j).mul (h.gradZ j)
  apply (small_sum hs).congr
  filter_upwards with x
  simp [T,coordinateFlux,grad,sub_mul,Finset.sum_sub_distrib,Matrix.one_apply]

theorem RegularEnd.radial_remainder (h : RegularEnd U D q) :
    EndSmall (q+(q+1)) (fun x =>
      radialContraction (coordinateFlux (D.B U) U.z) x - 4 * radialContraction (grad U.z) x) := by
  apply (small_sum fun i => (h.flux_component i).radial_factor i).congr
  filter_upwards with x
  simp only [sub_mul,Finset.sum_sub_distrib,radialContraction,mul_assoc,Finset.mul_sum]

end JSPPenrose.FixedProfileJet.Exterior
