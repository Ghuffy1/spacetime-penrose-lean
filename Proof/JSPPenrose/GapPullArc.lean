import JSPPenrose.GapComparisonBall
import JSPPenrose.SupportArc
import JSPPenrose.SupportContraction

/-! A straight line through the contact point maps to a quadratic arc. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior Matrix
open scoped Matrix.Norms.Elementwise RealInnerProductSpace
namespace SupportGap

variable {G H Y T P Q : CovariantTensor} {u v w : CartesianPoint} {b a t : ℝ}

variable {x y a₀ n : SpatialPoint} {R r L C δ : ℝ}
    {g : TensorField} {A : Set SpatialPoint}


open Elliptic CoupledWarp AsymptoticEnd ContinuousLinearMap
variable {B : CovariantTensor} {d : ℝ} {f : SpatialPoint → ℝ}


theorem comparisonMap_comp (x n : SpatialPoint) (B : CovariantTensor) (d : ℝ)
    (hf : ContDiffAt ℝ 2 f y) :
    ContDiffAt ℝ 2 (f ∘ comparisonMap x y n B d) x := by
  exact (show ContDiffAt ℝ 2 f (comparisonMap x y n B d x) by simpa using hf).comp x
    (((comparisonMap_smooth _ _ _ _ _).of_le (by simp)).contDiffAt)

theorem map_arc (x y n z : SpatialPoint) (B : CovariantTensor) (d : ℝ) :
    comparisonMap x y n B d ∘ supportArc x z 0 =
      supportArc y (act B z) ((-(d*‖z‖^2)) • n) := by
  ext t : 1
  simp only [Function.comp_apply,supportArc,smul_zero,add_zero,comparisonMap,
    add_sub_cancel_left,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  module

theorem pull_arc (x n z : SpatialPoint) (B : CovariantTensor) (d : ℝ)
    (hf : ContDiffAt ℝ 2 f y) :
    let u := f ∘ comparisonMap x y n B d
    fderiv ℝ u x z = fderiv ℝ f y (act B z) ∧
      secondForm u x z z = secondForm f y (act B z) (act B z) -
        2 * d * fderiv ℝ f y n * ‖z‖^2 := by
  intro u
  have h := arc_chain (comparisonMap_comp x n B d hf) z 0
  have h' := arc_chain hf (act B z) ((-(d*‖z‖^2)) • n)
  rw [Function.comp_assoc,map_arc,map_zero,mul_zero,add_zero] at h
  exact ⟨h.1.symm.trans h'.1,h.2.symm.trans (h'.2.trans (by rw [map_smul,smul_eq_mul]; ring))⟩

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
