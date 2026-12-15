import JSPPenrose.VariableTraceMomentum
import JSPPenrose.TimeWarpCost

/-! The stretched, tapered product retains strictly more energy margin than the trace cost. -/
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

def timeWarp (data : SmoothInitialData M) (σ : HorizonSign) (β : ℝ)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ a) :=
  traceField (warpedData data f a hf ha) (timeCoeff.smooth σ β hf)

theorem timeWarp.momentum (v : SpatialTangent p) :
    (timeWarp data σ β hf ha).momentumCovector p v =
      σ.factor * β * mvfderiv (I:=𝓡∂ 3) f p v := by
  unfold timeWarp
  rw [traceField.momentum,zero_tensor_momentum (data:=warpedData data f a hf ha)
    (fun _ => rfl), zero_apply,zero_sub, ← neg_mul]
  exact timeCoeff.derivative hf σ β p v

theorem timeWarp.slack (hm : 0 < m)
    (hg : m ≤ constraintMargin (warpedData data f a hf ha) p)
    (hbig : 4 ≤ m*a p) (hβ : β ∈ Icc (0:ℝ) 1)
    (ht : f p ∈ Icc (0:ℝ) 1) (ha₀ : a₀ ∈ Icc (0:ℝ) (m/4)) :
    TraceSlack (timeWarp data σ β hf ha) a₀ p := by
  let G := warpedData data f a hf ha
  let F := timeWarp data σ β hf ha
  have ht₀ : traceValue G p = 0 := zero_tensor_trace (fun _ => rfl) p
  have he : m ≤ G.intrinsicEnergyDensity p :=
    hg.trans (sub_le_self _ (Real.sqrt_nonneg _))
  have hc : Real.sqrt (F.intrinsicMomentumNormSq p) ≤ m/2 := by
    apply momentum_unit_cost hm.le
    intro v hv
    unfold F
    rw [timeWarp.momentum,abs_mul,abs_mul,abs_of_nonneg hβ.1,
      show |σ.factor| = 1 by cases σ <;> norm_num [HorizonSign.factor],one_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hβ.2).trans
      (warp_unit_derivative (data:=data) hf ha hm hbig v hv)
  have ht₁ : |traceValue F p| ≤ 3/2 := by
    unfold F timeWarp
    rw [traceField.trace,ht₀,zero_add,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [timeCoeff.small σ hβ ht]
  have he₁ : m ≤ F.intrinsicEnergyDensity p := by
    unfold F timeWarp
    rw [traceField.energy,ht₀,mul_zero,add_zero]
    exact he.trans (le_add_of_nonneg_right (by positivity))
  have hpay := mul_le_mul ha₀.2 ht₁ (abs_nonneg _) (by positivity)
  change a₀ * |traceValue F p| < F.intrinsicEnergyDensity p - _
  linarith only [hm,hpay,he₁,hc]

theorem timeWarp.level (σ : HorizonSign) (β : ℝ)
    {g : M → ℝ} (hv : mvfderiv (I:=𝓡∂ 3) g p ≠ 0) :
    lev (timeWarp data σ β hf ha) σ g p =
      lev (warpedData data f a hf ha) σ g p - β * f p := by
  unfold timeWarp
  rw [traceField.level _ σ hv]
  unfold timeCoeff
  cases σ <;> simp only [HorizonSign.factor] <;> ring

end JSPPenrose.FixedProfileJet.ExhaustionData
