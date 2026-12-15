import JSPPenrose.GapClearance

/-! The linearized conformal transport equation with one prescribed normal row. -/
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

def dilation (G T : CovariantTensor) (u w : CartesianPoint) : ℝ :=
  (u ⬝ᵥ (G *ᵥ w) - (1/2:ℝ) * (u ⬝ᵥ (T *ᵥ u))) / covSquare G u

def linearCorrection (G H T : CovariantTensor) (u w : CartesianPoint) :
    CovariantTensor × ℝ :=
  let a := dilation G T u w
  let Z := (1/2:ℝ) • T + a • G
  let v := G *ᵥ w - Z *ᵥ u
  ((Z + (vecMulVec u v - vecMulVec v u)) * H, a)

theorem skew_pair (hu : u ⬝ᵥ u = 1) (hv : u ⬝ᵥ v = 0) :
    let S := vecMulVec u v - vecMulVec v u
    Sᵀ = -S ∧ Sᵀ *ᵥ u = v := by
  dsimp only
  rw [transpose_sub,transpose_vecMulVec,transpose_vecMulVec]
  refine ⟨(neg_sub _ _).symm,?_⟩
  rw [sub_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,hu,dotProduct_comm v,hv]
  simp

theorem linear_equation (hg : Gᵀ = G) (hh : Hᵀ = H) (hi : H * G = 1)
    (ht : Tᵀ = T) (hu : u ⬝ᵥ u = 1) (hp : covSquare G u ≠ 0) (w : CartesianPoint) :
    let Q := (linearCorrection G H T u w).1
    let a := (linearCorrection G H T u w).2
    Qᵀ *ᵥ u = w ∧ Q * G + G * Qᵀ = T + (2 * a) • G := by
  let a := dilation G T u w
  let Z := (1/2:ℝ) • T + a • G
  let v := G *ᵥ w - Z *ᵥ u
  let S := vecMulVec u v - vecMulVec v u
  have hz : Zᵀ = Z := by
    unfold Z
    rw [transpose_add,transpose_smul,ht,transpose_smul,hg]
  have ho : u ⬝ᵥ v = 0 := by
    unfold v Z a dilation
    rw [dotProduct_sub,add_mulVec,smul_mulVec,smul_mulVec,dotProduct_add,
      dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      show u ⬝ᵥ (G *ᵥ u) = covSquare G u from rfl,div_mul_cancel₀ _ hp]
    ring
  obtain ⟨hs,hv⟩ := skew_pair hu ho
  change Sᵀ = -S at hs
  change Sᵀ *ᵥ u = v at hv
  change ((Z+S)*H)ᵀ *ᵥ u = w ∧ (Z+S)*H*G + G*((Z+S)*H)ᵀ = T + (2*a) • G
  constructor
  · rw [transpose_mul,hh,← mulVec_mulVec,transpose_add,hz,add_mulVec,hv]
    unfold v
    rw [add_sub_cancel,mulVec_mulVec,hi,one_mulVec]
  have he : (Z+S)*H*G = Z+S := by rw [mul_assoc,hi,mul_one]
  rw [he,← hg,← transpose_mul, hg,he,transpose_add,hz,hs]
  ext i j
  simp only [Z,Matrix.add_apply,Matrix.smul_apply,Matrix.neg_apply,smul_eq_mul]
  ring

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
