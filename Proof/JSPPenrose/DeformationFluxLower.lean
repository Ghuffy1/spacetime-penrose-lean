import JSPPenrose.DeformationDifference

/-! The lowered vector in the second equation, expressed by the height and the tensor in the trace equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

open FixedProfileJet (tensorPairing)
def System.load (S : System) (x : SpatialPoint) : CartesianPoint :=
  (4:ℝ) • differential S.z x + S.K x *ᵥ S.s x

def System.lower (S : System) (x : SpatialPoint) : CartesianPoint :=
  traceReverse S.g S.B x *ᵥ S.s x + S.F x • S.v x +
    (4:ℝ) • (differential S.t x - along S.s S.t x • S.v x)

theorem pairing_vector (T : CovariantTensor) (p q : CartesianPoint) :
    tensorPairing T p q = p ⬝ᵥ (T *ᵥ q) := by
  unfold tensorPairing
  rw [dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {S : System} {x : SpatialPoint}

theorem System.Matches.response_height (h : S.Matches x) :
    S.r x • differential S.t x = (4:ℝ) • differential S.z x -
      S.b x ^ 2 • (coordinateHessian S.g S.f x *ᵥ coordinateGradient S.g S.f x) := by
  have e : (S.r x)⁻¹ • ((4:ℝ) • differential S.z x -
      S.b x ^ 2 • (coordinateHessian S.g S.f x *ᵥ coordinateGradient S.g S.f x)) =
        differential S.t x := h.covector
  rw [← e,smul_inv_smul₀ (S.response_positive x).ne']

theorem System.Matches.load_eq (h : S.Matches x) :
    S.load x = S.r x • differential S.t x + S.sum x *ᵥ S.s x := by
  have eq : S.sum x = S.K x + S.b x • coordinateHessian S.g S.f x := rfl
  rw [System.load,h.response_height,eq,Matrix.add_mulVec,Matrix.smul_mulVec]
  have hh : S.b x • (coordinateHessian S.g S.f x *ᵥ S.s x) =
      S.b x ^ 2 • (coordinateHessian S.g S.f x *ᵥ coordinateGradient S.g S.f x) := by
    rw [h.s_normal,Matrix.mulVec_smul,smul_smul,pow_two]
  rw [hh]
  abel

theorem System.Matches.load_contraction (h : S.Matches x) :
    S.s x ⬝ᵥ S.load x = S.r x * along S.s S.t x + tensorPairing (S.sum x) (S.s x) (S.s x) := by
  rw [h.load_eq,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm (S.s x) (differential S.t x),
    pairing_vector]
  rfl

theorem System.Matches.lower_eq (h : S.Matches x) :
    S.lower x = S.load x - (S.axial x * (S.s x ⬝ᵥ S.load x)) • S.v x := by
  have hB : S.B x *ᵥ S.s x =
      S.sum x *ᵥ S.s x + S.p x • ((S.v x ⬝ᵥ S.s x) • differential S.t x +
        along S.s S.t x • S.v x) := by
    rw [h.difference_eq,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.add_mulVec,dyad_action,dyad_action]
    rfl
  have htr : tensorTrace S.g S.B x = (S.F x + S.axial x *
      tensorPairing (S.sum x) (S.s x) (S.s x)) + 2 * S.p x * along S.s S.t x := by
    rw [h.trace_difference,h.trace_sum]
  have w := h.load_contraction
  rw [System.lower,w,mul_add,← mul_assoc,S.axial_response,h.load_eq,h.response_eq,
    traceReverse,Matrix.sub_mulVec,Matrix.smul_mulVec,hB,htr,h.lowered]
  module

end JSPPenrose.Deformation
