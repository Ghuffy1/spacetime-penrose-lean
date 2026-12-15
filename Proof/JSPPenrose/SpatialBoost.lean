import JSPPenrose.OriginalSplice
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Spatial block of a Lorentz boost and its determinant. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative


theorem dot_components (p x : E) : ⟪p,x⟫ = ∑ i, p i * x i := by
  simp only [PiLp.inner_apply,Real.inner_apply]

theorem norm_components (x : E) : ‖x‖^2 = ∑ i, x i * x i := by
  rw [← dot_components,real_inner_self_eq_norm_sq]

def boostLinear (p : E) (c : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (innerSL ℝ p).smulRight (c • p)

theorem boostLinear_apply (p : E) (c : ℝ) (x : E) :
    boostLinear p c x = x + (c * ⟪p,x⟫) • p := by
  change x + ⟪p,x⟫ • c • p = _
  rw [smul_smul,mul_comm]

theorem boostLinear_det (p : E) (c : ℝ) :
    (boostLinear p c).toLinearMap.det = 1 + c * ‖p‖^2 := by
  let M : CovariantTensor := 1 + Matrix.replicateCol Unit (fun i => c*p i) *
    Matrix.replicateRow Unit (fun i => p i)
  have he : (boostLinear p c).toLinearMap = M.toLpLin 2 2 := by
    ext x i
    change boostLinear p c x i = (M.mulVec (WithLp.ofLp x)) i
    rw [boostLinear_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,dot_components]
    unfold M
    rw [Matrix.add_mulVec,Matrix.one_mulVec,Pi.add_apply,← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
    congr 1
    funext j
    ring
  rw [he,LinearMap.det_toLpLin]
  unfold M
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow,norm_components,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

structure Boost where
  m : ℝ
  γ : ℝ
  p : E
  positive : 0 < m
  future : 0 < γ
  shell : γ^2 = 1 + ‖p‖^2

variable (b : Boost)

theorem Boost.gamma_ge : 1 ≤ b.γ := by nlinarith [b.future,b.shell,sq_nonneg ‖b.p‖]

def Boost.spatial (b : Boost) : E →L[ℝ] E := boostLinear b.p (b.γ + 1)⁻¹

theorem Boost.determinant : b.spatial.toLinearMap.det = b.γ := by
  rw [spatial,boostLinear_det]
  have hp := b.future
  field_simp
  nlinarith [b.shell]

end JSPPenrose.RestCorrection
