import JSPPenrose.ExteriorCovariant

/-! The tangential projection and its axial regularization in coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {g : CovariantTensor} {v w : CartesianPoint} {a s b : ℝ}

def covSquare (g : CovariantTensor) (v : CartesianPoint) := v ⬝ᵥ (g *ᵥ v)

def tangentMatrix (g : CovariantTensor) (v : CartesianPoint) (a : ℝ) :=
  g - (covSquare g v + a)⁻¹ • vecMulVec (g *ᵥ v) (g *ᵥ v)

def tangentialValue (g K : CovariantTensor) (v : CartesianPoint) (H : CovariantTensor)
    (a b : ℝ) :=
  tensorTrace (tangentMatrix g v a) K +
    (Real.sqrt (covSquare g v + b))⁻¹ * tensorTrace (tangentMatrix g v a) H

theorem covSquare_pos (h : g.PosDef) (hv : v ≠ 0) : 0 < covSquare g v := by
  simpa only [covSquare,star_trivial] using h.dotProduct_mulVec_pos hv

theorem covSquare_nonneg (h : g.PosDef) (v : CartesianPoint) : 0 ≤ covSquare g v := by
  simpa only [covSquare,star_trivial] using h.posSemidef.dotProduct_mulVec_nonneg v

theorem covSquare_scale (g : CovariantTensor) (v : CartesianPoint) (a : ℝ) :
    covSquare g (a • v) = a^2 * covSquare g v := by
  rw [covSquare,covSquare,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul]
  ring

theorem projection_defect {a : ℝ} (ha : 0 ≤ a) (hv : 0 < covSquare g v) :
    covSquare (tangentMatrix g v a) v ≤ a := by
  have h : covSquare (tangentMatrix g v a) v =
      covSquare g v - (covSquare g v + a)⁻¹ * (covSquare g v)^2 := by
    unfold covSquare tangentMatrix
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,vecMulVec_mulVec,dotProduct_sub,
      dotProduct_smul,dotProduct_smul,dotProduct_comm (g *ᵥ v) v]
    simp only [covSquare,smul_eq_mul]
    rw [sq]
    rfl
  rw [h]
  have he : 0 < covSquare g v + a := by positivity
  field_simp
  nlinarith only [sq_nonneg a]

theorem covSquare_eq (g : CovariantTensor) (v : CartesianPoint) :
    (∑ i, ∑ j, g i j * (v i * v j)) = covSquare g v := by
  simp only [covSquare,dotProduct,Matrix.mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end JSPPenrose.FixedProfileJet.Exterior
