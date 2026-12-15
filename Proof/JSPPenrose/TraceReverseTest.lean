import JSPPenrose.TraceLevelTest
import JSPPenrose.ReflectedEquation

/-! Reversing the defining function and the second fundamental form reverses the expansion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f φ : SpatialPoint → ℝ} {ψ : ℝ → ℝ} {x : SpatialPoint}
  {g A : TensorField} {s τ : ℝ}

theorem projection_neg (m : CovariantTensor) (v : CartesianPoint) :
    covSquare m (-v) = covSquare m v ∧ tangentMatrix m (-v) 0 = tangentMatrix m v 0 := by
  have h : covSquare m (-v) = covSquare m v := by
    simpa only [neg_one_smul,neg_sq,one_pow,one_mul] using covSquare_scale m v (-1)
  refine ⟨h,?_⟩
  ext i j
  simp only [tangentMatrix,h,Matrix.sub_apply,Matrix.smul_apply,vecMulVec_apply,
    Matrix.mulVec_neg,Pi.neg_apply,neg_mul_neg]

theorem dual_grad_neg (φ : SpatialPoint → ℝ) (x : SpatialPoint) :
    grad (fun z => -φ z) x = -grad φ x :=
  funext fun i => partialDerivative_neg i φ x

theorem levelTest_reverse {K L : TensorField} (hg : g =ᶠ[𝓝 x] A)
    (hk : K x = -L x) (φ : SpatialPoint → ℝ) (s : ℝ) :
    levelTest g K s (fun z => -φ z) x = -levelTest A L s φ x := by
  have e := projection_neg (A x)⁻¹ (grad φ x)
  rw [levelTest,levelTest,hg.eq_of_nhds,hk,smul_neg,dual_grad_neg,
    SheetReflection.mirror_hessian hg]
  simp only [tangentialValue,e.1,e.2,tensorTrace,Matrix.neg_apply,mul_neg,
    Finset.sum_neg_distrib,neg_add]

end JSPPenrose.FixedProfileJet.Exterior
