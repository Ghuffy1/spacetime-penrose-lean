import JSPPenrose.TimeMomentumCost

/-! Stretching the time direction using the same cutoff as the trace field controls the derivative on each new unit sphere. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}


open FiberBundle RestCorrection
variable {ψ : M → ℝ} (hψ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ ψ)
set_option maxHeartbeats 450000


variable {m β a₀ : ℝ} {a : M → ℝ} {σ : HorizonSign}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ a)

theorem warp_unit_derivative (hm : 0 < m) (hbig : 4 ≤ m * a p)
    (v : SpatialTangent p) (hu : (warpedData data f a hf ha).metric.inner p v v = 1) :
    |mvfderiv (I:=𝓡∂ 3) f p v| ≤ m/4 := by
  let d := mvfderiv (I:=𝓡∂ 3) f p v
  change warpedInner data f a p v v = 1 at hu
  rw [warpedInner_apply] at hu
  have hv : (a p * |d|)^2 ≤ 1 := by
    rw [mul_pow,sq_abs,pow_two d]
    exact le_trans (le_add_of_nonneg_left (data.metric_nonneg p v)) hu.le
  have hl : a p * |d| ≤ 1 := by nlinarith
  change |d| ≤ m/4
  linarith only [mul_le_mul_of_nonneg_right hbig (abs_nonneg d),mul_le_mul_of_nonneg_left hl hm.le]

def timeCoeff (σ : HorizonSign) (β : ℝ) (f : M → ℝ) (p : M) : ℝ :=
  -(σ.factor * β / 2) * f p

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem timeCoeff.smooth (σ : HorizonSign) (β : ℝ)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (timeCoeff σ β f) :=
  contMDiff_const.mul hf

omit [IsManifold (𝓡∂ 3) ∞ M] in
include hf in
theorem timeCoeff.derivative (σ : HorizonSign) (β : ℝ) (p : M) (v : SpatialTangent p) :
    -2 * mvfderiv (I:=𝓡∂ 3) (timeCoeff σ β f) p v =
        σ.factor * β * mvfderiv (I:=𝓡∂ 3) f p v := by
  have h := congrArg (fun derivative => derivative v)
    (mvfderiv_fun_mul (f:=fun _ : M => -(σ.factor * β / 2)) (g:=f)
      mdifferentiableAt_const (hf.mdifferentiableAt (x:=p) (by simp)))
  simp only [mvfderiv_const, add_apply, smul_apply, smul_eq_mul, zero_apply, mul_zero,
    add_zero] at h
  unfold timeCoeff
  rw [h]
  ring

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem timeCoeff.small (σ : HorizonSign) (hβ : β ∈ Icc (0:ℝ) 1)
    (ht : f p ∈ Icc (0:ℝ) 1) : |timeCoeff σ β f p| ≤ 1/2 := by
  unfold timeCoeff
  rw [abs_mul,abs_neg,abs_div,abs_mul,abs_of_nonneg hβ.1,abs_of_nonneg ht.1,
    show |σ.factor| = 1 by cases σ <;> norm_num [HorizonSign.factor],one_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [mul_le_mul hβ.2 ht.2 ht.1 zero_le_one]

end JSPPenrose.FixedProfileJet.ExhaustionData
