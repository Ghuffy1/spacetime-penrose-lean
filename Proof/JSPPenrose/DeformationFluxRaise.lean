import JSPPenrose.DeformationFluxLower

/-! Raising the total geometric flux with the original metric gives the principal rank-one modification of the scalar and tensor loads. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {S : System} {x : SpatialPoint}

theorem System.Matches.current_eq (h : S.Matches x) (T : TensorField) :
    current S.g T S.l S.f S.t x =
      charge S.g S.l S.f S.t x • (S.inv x *ᵥ (T x *ᵥ S.s x)) := by
  have he : tensorVectorCovector T (shiftVector S.g S.l S.f) x =
      lapseWeight S.g S.l S.f x • (T x *ᵥ S.s x) := by
    change T x *ᵥ shiftVector S.g S.l S.f x = _
    rw [h.patch.shift,Matrix.mulVec_smul]
    rfl
  dsimp only [current,vectorFlux,covectorFlux,charge,System.inv]
  rw [he,Matrix.mulVec_smul,smul_smul,smul_smul]
  congr 1
  ring

theorem System.Matches.graph_gradient (h : S.Matches x) :
    coordinateGradient S.G S.t x =
      S.inv x *ᵥ (differential S.t x - along S.s S.t x • S.v x) := by
  rw [gradient_as_vector,h.inverse,Matrix.sub_mulVec,dyad_action,Matrix.mulVec_sub,
    Matrix.mulVec_smul,h.raised,dotProduct_comm (S.s x)]
  rfl

theorem System.Matches.height_flux (h : S.Matches x) :
    heightFlux S.G S.l S.t x =
      charge S.g S.l S.f S.t x • (S.inv x *ᵥ (differential S.t x - along S.s S.t x • S.v x)) := by
  unfold heightFlux vectorFlux charge density lapseWeight
  rw [h.graph_gradient,smul_smul,show Real.sqrt (S.G x).det =
    Real.sqrt (S.g x).det * weight S.g S.l S.f x from graph_density _ _ h.patch.positive]
  congr 1
  ring

theorem System.Matches.scalar_current (h : S.Matches x) :
    scalarCurrent S.g S.l S.f S.t S.F x =
      charge S.g S.l S.f S.t x • (S.inv x *ᵥ (S.F x • S.v x)) := by
  unfold scalarCurrent
  rw [h.patch.current_metric,Matrix.mulVec_smul,h.raised,smul_comm]
  rfl

theorem System.Matches.flux_raised (h : S.Matches x) :
    S.flux x = charge S.g S.l S.f S.t x • (S.inv x *ᵥ S.lower x) := by
  change current S.g (traceReverse S.g S.K) S.l S.f S.t x -
    current S.g (traceReverse S.g S.A) S.l S.f S.t x +
      scalarCurrent S.g S.l S.f S.t S.F x + (4:ℝ) • heightFlux S.G S.l S.t x = _
  rw [h.current_eq,h.current_eq,h.scalar_current,h.height_flux,System.lower,
    System.B,reverse_sub,Pi.sub_apply,Matrix.sub_mulVec,Matrix.mulVec_add,Matrix.mulVec_add,
    Matrix.mulVec_sub]
  simp only [Matrix.mulVec_sub,Matrix.mulVec_smul,smul_add,smul_sub]
  module

theorem System.Matches.flux_rank_one (h : S.Matches x) :
    S.flux x = (density S.g x * S.u x) •
      (S.inv x *ᵥ S.load x - (S.axial x * (S.s x ⬝ᵥ S.load x)) • S.s x) := by
  rw [h.flux_raised,h.lower_eq,h.charge_eq,Matrix.mulVec_sub,Matrix.mulVec_smul,h.raised]

end JSPPenrose.Deformation
