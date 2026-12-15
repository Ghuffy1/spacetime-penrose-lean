import JSPPenrose.DeformationSlope

/-! Identifying the tensor in the quadratic source with the difference of the original and auxiliary tensors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

open FixedProfileJet (tensorPairing)

theorem dyad_action (p q r : CartesianPoint) :
    Matrix.vecMulVec p q *ᵥ r = (q ⬝ᵥ r) • p := by
  ext i
  simp [Matrix.mulVec,dotProduct,Matrix.vecMulVec,Finset.mul_sum,
    mul_comm,mul_left_comm]

theorem dyad_trace (g : CovariantTensor) (p q : CartesianPoint) :
    contract g (Matrix.vecMulVec p q) = p ⬝ᵥ (g⁻¹ *ᵥ q) := by
  unfold contract
  rw [dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.vecMulVec_apply]
  ring

theorem scaled_pairing (T : CovariantTensor) (b : ℝ) (p : CartesianPoint) :
    tensorPairing T (b • p) (b • p) = b ^ 2 * tensorPairing T p p := by
  unfold tensorPairing
  simp only [Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem trace_add_scaled (g U V W : CovariantTensor) (p : ℝ) :
    contract g (U + p • (V+W)) = contract g U + p * (contract g V + contract g W) := by
  simp only [contract,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  simp only [mul_left_comm p]

variable {S : System} {x : SpatialPoint}

theorem System.Matches.sum_eq (h : S.Matches x) :
    S.sum x = S.K x + (S.l x / weight S.g S.l S.f x) • coordinateHessian S.g S.f x := by
  change S.K x + S.b x • coordinateHessian S.g S.f x = _
  rw [h.flux_weight]

theorem System.Matches.difference_eq (h : S.Matches x) :
    S.B x = S.sum x + S.p x • (Matrix.vecMulVec (differential S.t x) (S.v x) +
      Matrix.vecMulVec (S.v x) (differential S.t x)) := by
  rw [h.sum_eq]
  unfold System.B System.A System.v
  ext i j
  simp only [Pi.sub_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.vecMulVec_apply,Pi.smul_apply,auxiliaryTensor,differential]
  rw [h.lapse_derivative,h.lapse_derivative,h.flux_weight]
  ring

theorem System.Matches.jet_difference (h : S.Matches x) :
    FixedProfileJet.differenceTensor (S.inv x) (S.K x) S.n S.hn (S.jet x) = S.B x := by
  unfold FixedProfileJet.differenceTensor
  rw [h.covector,h.height,h.difference_eq]
  rfl

theorem System.Matches.trace_difference (h : S.Matches x) :
    tensorTrace S.g S.B x = contract (S.g x) (S.sum x) + 2 * S.p x * along S.s S.t x := by
  change contract (S.g x) (S.B x) = _
  rw [h.difference_eq,trace_add_scaled,dyad_trace,dyad_trace]
  change _ + _ * (differential S.t x ⬝ᵥ (S.inv x *ᵥ S.v x) +
    S.v x ⬝ᵥ coordinateGradient S.g S.t x) = _
  rw [h.raised,h.height_pairing]
  change _ + _ * (along S.s S.t x + along S.s S.t x) = _
  ring

theorem System.Matches.trace_sum (h : S.Matches x) :
    contract (S.g x) (S.sum x) =
      S.F x + S.axial x * tensorPairing (S.sum x) (S.s x) (S.s x) := by
  have hF : contract (S.g x) (S.sum x) -
      S.c x * tensorPairing (S.sum x) (coordinateGradient S.g S.f x) (coordinateGradient S.g S.f x) =
      S.F x := h.trace
  rw [← hF,h.s_normal,scaled_pairing,h.correction_eq]
  ring

end JSPPenrose.Deformation
