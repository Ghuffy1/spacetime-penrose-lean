import JSPPenrose.AMOuterMinGreen
import JSPPenrose.AMOuterMinReaction

/-! A smooth interior forcing with independent core and cutoff penalties. -/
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

def force (D : SmoothInitialData M) (δ L : ℝ) (a b ψ : M → ℝ) (x : M) :=
  δ * (1 - 2*a x) + L * speed D ψ x ^ 2 * (1 - 2*b x)

theorem force_smooth (D : SmoothInitialData M) (δ L : ℝ)
    (ha : SmoothUnit a) (hb : SmoothUnit b) (hψ : SmoothUnit ψ) :
    C∞ (force D δ L a b ψ) :=
  (contMDiff_const.mul (contMDiff_const.sub (contMDiff_const.mul ha.1))).add
    ((contMDiff_const.mul (speed_pow_smooth D hψ.1)).mul
      (contMDiff_const.sub (contMDiff_const.mul hb.1)))

theorem force_eq (D : SmoothInitialData M) (δ L : ℝ) (a b : M → ℝ)
    (h : ψ =ᶠ[𝓝 p] fun _ => (1:ℝ)) : force D δ L a b ψ p = δ * (1-2*a p) := by
  simp [force,speed_zero D h]

theorem trace_weight (D : SmoothInitialData M) (u : M → ℝ) (p : M) :
    2 + 1 / D.jangWeight u p ^ 2 ∈ Icc (2:ℝ) 3 := by
  have h : 1 ≤ D.jangWeight u p ^ 2 := one_le_pow₀ (Gradient.weight_one D u p)
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith [one_div_le_one_div_of_le zero_lt_one h]⟩

def discrepancy (D : SmoothInitialData M) (ψ v f : M → ℝ) (x : M) :=
  speed D (cutoff ψ) x * |v x - f x|

def penalty (δ L C : ℝ) := 3 * δ + 3 * L * C ^ 2 + 4 * C

theorem force_bound (E : Set M) (p : M) (u : M → ℝ)
    (hδ : 0 < δ) (hL : 0 < L) (ha : SmoothUnit a) (hb : SmoothUnit b)
    (hψ : SmoothUnit ψ) (hc : speed D ψ p ≤ C) (hv : SmoothUnit v) (hf : SmoothUnit f) :
    2*δ*cutoff ψ p*|v p-mark E p| + 2*discrepancy D ψ v f p ≤
      cutoff ψ p*(v p-f p)*((2+1/D.jangWeight u p^2)*force D δ L a b ψ p) +
      2/L + penalty δ L C * |f p-mark E p| +
        (6*δ)*|a p-mark E p| + (6*L*C ^ 2)*|b p-mark E p| := by
  have hz := speed_nonneg D ψ p
  have hi := mark_binary E p
  have h₁ := weighted_fidelity hi (hv.2 p) (hf.2 p) (ha.2 p)
    ((cutoff_unit hψ).2 p) (trace_weight D u p) (show δ ∈ Icc (0:ℝ) δ from ⟨hδ.le,le_rfl⟩)
  have h₂ := weighted_fidelity hi (hv.2 p) (hf.2 p) (hb.2 p)
    ((cutoff_unit hψ).2 p) (trace_weight D u p) (show L * speed D ψ p ^ 2 ∈ Icc (0:ℝ) (L*C ^ 2)
      from ⟨by positivity,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hc _) hL.le⟩)
  have ht := cutoff_trade (hψ.2 p) ⟨hz,hc⟩ hL (hv.2 p) hi (f p)
  rw [discrepancy,speed_cutoff D hψ,penalty,force]
  unfold cutoff at *
  linarith only [h₁,h₂,ht]

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
