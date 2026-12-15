import JSPPenrose.GapChartTransport

/-! Congruence of a Hessian under a linear substitution and its dual action on a trace. -/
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


variable {B : CovariantTensor} {d s l k : ℝ} {K : TensorField} {f : SpatialPoint → ℝ}
open AsymptoticEnd


theorem contract_trace (P H : CovariantTensor) : tensorTrace P H = (P * Hᵀ).trace := by
  simp only [tensorTrace,Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply]

theorem trace_transform (P H B : CovariantTensor) :
    tensorTrace P (Bᵀ * H * B) = tensorTrace (B * P * Bᵀ) H := by
  rw [contract_trace,contract_trace,transpose_mul,transpose_mul,transpose_transpose,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm _ B]
  simp only [Matrix.mul_assoc]

theorem contract_smul (P H : CovariantTensor) (a : ℝ) :
    tensorTrace (a • P) H = a * tensorTrace P H := by
  rw [contract_trace,Matrix.smul_mul,trace_smul,contract_trace,smul_eq_mul]

theorem contract_smul' (P H : CovariantTensor) (a : ℝ) :
    tensorTrace P (a • H) = a * tensorTrace P H := by
  rw [contract_trace,transpose_smul,Matrix.mul_smul,trace_smul,contract_trace,smul_eq_mul]

theorem contract_sub (P H T : CovariantTensor) :
    tensorTrace P (H-T) = tensorTrace P H - tensorTrace P T := by
  rw [contract_trace,transpose_sub,Matrix.mul_sub,trace_sub,contract_trace,contract_trace]

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
