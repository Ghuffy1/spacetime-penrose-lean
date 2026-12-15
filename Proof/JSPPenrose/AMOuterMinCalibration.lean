import JSPPenrose.AMOuterMinForce

/-! Pointwise localized calibration inequality for a truncated capillary graph. -/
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

def fitted (ψ v f : M → ℝ) (x : M) := cutoff ψ x * (v x - f x)

def cost (D : SmoothInitialData M) (ψ f : M → ℝ) (x : M) := cutoff ψ x * speed D f x

def miss (E : Set M) (f : M → ℝ) (x : M) := |f x - mark E x|

def residual (E : Set M) (ψ v : M → ℝ) (x : M) := cutoff ψ x * miss E v x

theorem fitted_smooth (hψ : SmoothUnit ψ) (hv : SmoothUnit v) (hf : SmoothUnit f) :
    C∞ (fitted ψ v f) := (cutoff_unit hψ).1.mul (hv.1.sub hf.1)

theorem fitted_support (ψ v f : M → ℝ) : tsupport (fitted ψ v f) ⊆ tsupport ψ :=
  (show tsupport (fitted ψ v f) ⊆ tsupport (cutoff ψ) from tsupport_mul_subset_left).trans
    (cutoff_support ψ)

theorem action_fitted (hψ : SmoothUnit ψ) (hu : C∞ u) (hf : SmoothUnit f)
    (hα : 0 < α) (hB : ∀ t, |deriv Real.smoothTransition t| ≤ B)
    (hν : 0 ≤ ν) (hW : ν*D.jangWeight u p^3 ≤ 1/4) :
    cost D ψ (ramp α ∘ u) p ≤
      action D u ν (fitted ψ (ramp α ∘ u) f) p + cost D ψ f p +
      discrepancy D ψ (ramp α ∘ u) f p + B*α := by
  let v := ramp α ∘ u
  have hv := ramp_admissible α hu
  have h₁ := action_transition D (ramp_smooth α) hu hν (ramp_slope hα hB (u p))
  have h₂ := (le_abs_self _).trans (action_bound D f hν hW)
  have hc := (cutoff_unit hψ).2 p
  have h₃ : -((v p-f p)*action D u ν (cutoff ψ) p) ≤ speed D (cutoff ψ) p * |v p-f p| := (neg_le_abs ((v p-f p)*action D u ν (cutoff ψ) p)).trans (by
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (action_bound D _ hν hW) (abs_nonneg _))
  have h₄ : cutoff ψ p * (B*α) ≤ B*α := mul_le_of_le_one_left
    (mul_nonneg ((abs_nonneg _).trans (hB 0)) hα.le) hc.2
  unfold cost discrepancy fitted
  rw [action_product D u ν (cutoff_unit hψ).1 hv.1 hf.1]
  unfold v at h₃
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left h₁ hc.1,mul_le_mul_of_nonneg_left h₂ hc.1]

theorem calibration (E : Set M) (hψ : SmoothUnit ψ) (hu : C∞ u) (hf : SmoothUnit f)
    (hα : 0 < α) (hB : ∀ t, |deriv Real.smoothTransition t| ≤ B)
    (hm : 0 < m) (hβ : 0 < β) (hmβ : m ≤ α * β) (hν : 0 ≤ ν)
    (hW : ν*D.jangWeight u p^3 ≤ 1/4) (hδ : 0 < δ) (hL : 0 < L)
    (ha : SmoothUnit a) (hb : SmoothUnit b) (hc : speed D ψ p ≤ C)
    (he : Equation D (force D δ L a b ψ) u m ν p) :
    2*δ*residual E ψ (ramp α ∘ u) p + cost D ψ (ramp α ∘ u) p +
        discrepancy D ψ (ramp α ∘ u) f p ≤
      green D u ν (fitted ψ (ramp α ∘ u) f) p + cost D ψ f p +
        (β+B*α+2/L) + penalty δ L C * miss E f p + (6*δ)*miss E a p +
        (6*L*C ^ 2)*miss E b p := by
  have hv := ramp_admissible α hu
  have h₁ := action_fitted hψ hu hf hα hB hν hW
  have h₂ := force_bound E p u hδ hL ha hb hψ hc hv hf
  have hc' := (cutoff_unit hψ).2 p
  have h₃ := mul_le_mul_of_nonneg_left (ramp_capillary (hf.2 p) hα hm hβ hmβ (t:=u p)) hc'.1
  rw [green_eq hu (fitted_smooth hψ hv hf) he]
  unfold residual miss
  rw [show fitted ψ (ramp α ∘ u) f p =
    cutoff ψ p*((ramp α ∘ u) p - f p) from rfl]
  rw [Function.comp_apply] at h₂
  simp only [Function.comp_apply]
  linarith only [h₁,h₂,h₃,mul_le_of_le_one_left hβ.le hc'.2]

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
