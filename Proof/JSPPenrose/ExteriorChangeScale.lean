import JSPPenrose.ExteriorRay

/-! Changing a smallness estimate from the radial weight to a larger scale along a subsequence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

structure Scaling (a b : ℕ → ℝ) (φ : ℕ → ℕ) (e : ℝ) : Prop where
  pos : ∀ i, 0 < b i
  inc : StrictMono φ
  ratio : Tendsto (fun i => (a (φ i))⁻¹ * b (φ i)) atTop (𝓝 e)

variable {a b : ℕ → ℝ} {φ : ℕ → ℕ} {e : ℝ} (h : Scaling a b φ e)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

include h

theorem Scaling.small {f : ℕ → E}
    (hf : Tendsto (fun i => (b i)⁻¹ • f i) atTop (𝓝 0)) :
    Tendsto (fun i => (a (φ i))⁻¹ • f (φ i)) atTop (𝓝 0) := by
  have t := h.ratio.smul (hf.comp h.inc.tendsto_atTop)
  rw [smul_zero] at t
  refine t.congr fun i => ?_
  simp only [Function.comp_apply,smul_smul,mul_assoc,mul_inv_cancel₀ (h.pos _).ne',mul_one]

theorem Scaling.square {f : ℕ → E}
    (hf : Tendsto (fun i => ((b i)⁻¹)^2 • f i) atTop (𝓝 0)) :
    Tendsto (fun i => ((a (φ i))⁻¹)^2 • f (φ i)) atTop (𝓝 0) := by
  have t := (h.ratio.pow 2).smul (hf.comp h.inc.tendsto_atTop)
  rw [smul_zero] at t
  refine t.congr fun i => ?_
  simp only [Function.comp_apply,smul_smul,← mul_pow,mul_assoc,mul_inv_cancel₀ (h.pos _).ne',mul_one]

theorem Scaling.scalar {f : ℕ → ℝ}
    (hf : Tendsto (fun i => (b i)⁻¹ * f i) atTop (𝓝 0)) :
    Tendsto (fun i => (a (φ i))⁻¹ * f (φ i)) atTop (𝓝 0) :=
  h.small (f:=f) hf

theorem Scaling.weight {f : ℕ → ℝ}
    (hf : Tendsto (fun i => f i / (b i)^2) atTop (𝓝 0)) :
    Tendsto (fun i => f (φ i) / (a (φ i))^2) atTop (𝓝 0) := by
  simp only [div_eq_inv_mul,← inv_pow] at hf ⊢
  exact h.square (f:=f) hf

end JSPPenrose.FixedProfileJet.Exterior
