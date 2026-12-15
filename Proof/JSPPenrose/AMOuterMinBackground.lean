import JSPPenrose.AMOuterMinCore
import JSPPenrose.ConstantTraceConstraints

/-! Uniform background bounds on an arbitrary compact core after damping the pinning tensor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

open Gradient

theorem scale_estimate {e t B : ℝ} (hδ : 0 ≤ δ) (h : δ * B ≤ C) (he : 0 ≤ e)
    (ht : |t| ≤ B * e) : |δ * t| ≤ C * e := by
  rw [abs_mul,abs_of_nonneg hδ]
  exact (mul_le_mul_of_nonneg_left ht hδ).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h he)

theorem scale_background (hbase : Bounds D ψ C p)
    (ha : SmoothUnit a) (hb : Bounds (baseData D ha) ψ B p)
    (hδ : 0 ≤ δ) (h : δ * B ≤ C) : Bounds (coreData D ha δ) ψ C p := by
  let D' := baseData D ha
  refine ⟨hbase.one,?_,?_,hbase.ric,?_,?_,hbase.grad,hbase.lap,hbase.hess⟩
  · rw [coreData,affineSecondFundamental_trace,mul_zero,add_zero,abs_mul,abs_of_nonneg hδ]
    exact (mul_le_mul_of_nonneg_left hb.trace hδ).trans h
  · intro v w
    rw [coreData,affineSecondFundamental_apply,zero_mul,add_zero,abs_mul,abs_of_nonneg hδ]
    refine (mul_le_mul_of_nonneg_left (hb.form v w) hδ).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (D'.tangentNorm_nonneg p v)) (D'.tangentNorm_nonneg p w)
  · intro v
    rw [coreData,affineSecondFundamental_trace_derivative]
    exact scale_estimate hδ h (D'.tangentNorm_nonneg p v) (hb.dtrace v)
  · intro v
    rw [coreData,affineSecondFundamental_derivative]
    exact scale_estimate hδ h (pow_nonneg (D'.tangentNorm_nonneg p v) _) (hb.dform v)

theorem uniform_background (D : SmoothInitialData M) (hT : IsCompact T) (hψ : C∞ ψ) (A : ℝ) :
    ∃ C, A ≤ C ∧ 1 ≤ C ∧
      ∀ (a : M → ℝ) (ha : SmoothUnit a), ∃ d > (0:ℝ),
        ∀ δ ∈ Icc (0:ℝ) d, ∀ p ∈ T, Bounds (coreData D ha δ) ψ C p := by
  obtain ⟨C,hA,hC,hb⟩ := compact_bounds D hT hψ A
  refine ⟨C,hA,hC,?_⟩
  intro a ha
  obtain ⟨B,_,_,hb'⟩ := compact_bounds (baseData D ha) hT hψ 0
  obtain ⟨d,hd,hh⟩ := small_scale (zero_lt_one.trans_le hC) B
  exact ⟨d,hd,fun δ hδ p hp => scale_background (hb p hp) ha (hb' p hp) hδ.1 (hh δ hδ)⟩

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
