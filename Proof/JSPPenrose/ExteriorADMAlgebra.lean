import JSPPenrose.ExteriorCurrentRemainder
import JSPPenrose.ADMFlux

/-! Trace contraction of the linear conformal variation in three dimensions with the ADM normalization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {D : Parameters} {U : Fields} {q : ℝ}

def entryDefect (g H : TensorField) (z : SpatialPoint → ℝ) (i j k : SpatialIndex) (x : SpatialPoint) :=
  partialDerivative k (fun y => H y i j) x - partialDerivative k (fun y => g y i j) x -
    4 * grad z x k * (1:CovariantTensor) i j

theorem defect_sum (g H : TensorField) (z : SpatialPoint → ℝ) (x : SpatialPoint) :
    (∑ i, ∑ j, (entryDefect g H z i j j x - entryDefect g H z j j i x)*(x i / ‖x‖)) =
      energyFluxIntegrand H x - energyFluxIntegrand g x + 8 * radialContraction (grad z) x := by
  simp only [energyFluxIntegrand,radialContraction,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [entryDefect,Matrix.one_apply_eq,Matrix.one_apply,sub_mul,Finset.sum_sub_distrib]
  simp [SpatialIndex,mul_ite]
  ring

theorem adm_remainder {g H : TensorField} {z : SpatialPoint → ℝ}
    (h : ∀ i j k, EndSmall q (entryDefect g H z i j k)) :
    EndSmall q (fun x => energyFluxIntegrand H x - energyFluxIntegrand g x +
      8 * radialContraction (grad z) x) := by
  apply (small_sum fun i => small_sum fun j => ((h i j j).sub (h j j i)).radial_factor i).congr
  exact Eventually.of_forall (defect_sum g H z)

theorem join_remainders {a b c d : SpatialPoint → ℝ}
    (h : EndSmall q (fun x => a x - b x + 8 * c x))
    (k : EndSmall q (fun x => d x - 4 * c x)) :
    EndSmall q (fun x => a x - b x + 2*d x) := by
  apply (h.add (k.const_mul 2)).congr
  filter_upwards with x
  ring

end JSPPenrose.FixedProfileJet.Exterior
