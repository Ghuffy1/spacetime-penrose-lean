import JSPPenrose.AMOuterWallTrials
import JSPPenrose.CutSectionFit

/-! Green test positive on a compact regular contact set and nonnegative on a prescribed compact side. -/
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

open Robinson.Cuts
variable {χ : ℝ → ℝ}

theorem pocket_coefficient (D : SmoothInitialData M) (hF : C∞ F) (hc : IsCompact K)
    (hr : ∀ x, F x = 0 → mvfderiv (I:=𝓡∂ 3) F x ≠ 0) :
    ∃ δ > (0:ℝ), ∀ x ∈ K, F x = 0 → 0 < δ * D.laplacian F x + speed D F x ^ 2 := by
  let A := K ∩ {x | F x = 0}
  have ha : IsCompact A := hc.inter_right (isClosed_eq hF.continuous continuous_const)
  have hp (x : M) (hx : x ∈ A) : 0 < speed D F x ^ 2 := pow_pos (D.gradient_norm_pos (hr _ hx.2)) 2
  have hv : ContinuousOn (fun x => D.laplacian F x / speed D F x ^ 2) A :=
    (lap_cont D hF).continuousOn.div (speed_pow_smooth D hF).continuous.continuousOn
      (fun _ h => (hp _ h).ne')
  obtain ⟨C,hC⟩ := ha.exists_bound_of_continuousOn hv
  refine ⟨1/(|C|+1),by positivity,?_⟩
  intro x hx he
  have ha' : x ∈ A := ⟨hx,he⟩
  have hh := hC x ha'
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (hp _ ha'),div_le_iff₀ (hp _ ha')] at hh
  rw [one_div,inv_mul_eq_div,← neg_lt_iff_pos_add,lt_div_iff₀ (by positivity : 0 < |C|+1)]
  nlinarith only [hp _ ha',mul_le_mul_of_nonneg_right (le_abs_self C) (hp _ ha').le,
    (neg_le_abs _).trans hh]

theorem pocket_value (D : SmoothInitialData M) (hF : C∞ F)
    (hχ : ContDiff ℝ ∞ χ) (δ : ℝ) (p : M) :
    D.scalarGreenIntegrand F ((fun s => (δ+s)*χ s) ∘ F) p =
      χ (F p) * ((δ+F p)*D.laplacian F p + speed D F p ^ 2) +
        (δ+F p) * deriv χ (F p) * speed D F p ^ 2 := by
  let φ := fun s => (δ+s)*χ s
  have hφ : ContDiff ℝ ∞ φ := (contDiff_const.add contDiff_id).mul hχ
  have hd : deriv φ (F p) = 1 * χ (F p) + (δ+F p) * deriv χ (F p) :=
    (((hasDerivAt_id' (F p)).const_add δ).mul ((hχ.differentiable (by simp) (F p)).hasDerivAt)).deriv
  rw [scalarGreenIntegrand,← D.gradient_pairing,D.gradient_smooth_scalar_comp hφ hF,
    map_smul,_root_.smul_apply,smul_eq_mul,← D.tangentNorm_sq,speed,hd]
  simp only [Function.comp_apply]
  ring

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
