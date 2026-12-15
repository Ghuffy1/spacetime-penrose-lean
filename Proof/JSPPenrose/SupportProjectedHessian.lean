import JSPPenrose.SupportGram
import JSPPenrose.SupportContraction

/-! Tangential traces of covariant Hessians at a contact of two regular level surfaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f φ : SpatialPoint → ℝ} {ψ : ℝ → ℝ} {x : SpatialPoint}
  {g A : TensorField} {s τ : ℝ}

theorem SupportsBelow.projected (h : SupportsBelow φ f x) (hf : ContDiffAt ℝ 2 f x)
    (hφ : ContDiffAt ℝ 2 φ x) (hreg : grad f x ≠ 0) {a : ℝ} (ha : 0 < a)
    (he : ∀ v, fderiv ℝ φ x v = a * fderiv ℝ f x v) {m : CovariantTensor}
    (hm : m.PosDef) (g : TensorField) :
    let P := tangentMatrix m (grad f x) 0
    tensorTrace P (coordinateHessian g φ x) ≤ a * tensorTrace P (coordinateHessian g f x) := by
  intro P
  obtain ⟨W,hw,hW⟩ := tangent_gram hm hreg
  let B := fun _ : SpatialPoint => P
  have hL : L B φ x ≤ a * L B f x := by
    unfold L B P hess
    rw [contracted_realize hφ hW,contracted_realize hf hW,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => h.second hf hφ hreg ha he ?_
    exact (realize_pair _ _ _).trans (hw i)
  have hg : grad φ x = a • grad f x := funext fun i => he (spatialDirection i)
  change (∑ i, ∑ j, B x i j * coordinateHessian g φ x i j) ≤
    a * (∑ i, ∑ j, B x i j * coordinateHessian g f x i j)
  rw [← covL_eq,← covL_eq,covL,covL,hg,mul_sub,Finset.mul_sum]
  refine sub_le_sub hL (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm a]

theorem projection_rescale {m : CovariantTensor} {v : CartesianPoint} {a : ℝ} (ha : 0 < a)
    (hp : 0 < covSquare m v) :
    tangentMatrix m (a • v) 0 = tangentMatrix m v 0 := by
  ext i j
  simp only [tangentMatrix,covSquare_scale,Matrix.sub_apply,Matrix.smul_apply,
    vecMulVec_apply,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,add_zero]
  field_simp

end JSPPenrose.FixedProfileJet.Exterior
