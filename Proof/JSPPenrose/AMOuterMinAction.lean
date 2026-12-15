import JSPPenrose.AMOuterMinBasic

/-! Unit norm and the lower calibration estimate for the viscous graph flux. -/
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

def action (D : SmoothInitialData M) (u : M → ℝ) (ν : ℝ) (g : M → ℝ) (x : M) :=
  ((D.jangWeight u x)⁻¹ + ν) * mvfderiv (I:=𝓡∂ 3) g x (D.gradient u x)

theorem coefficient_bound {W s : ℝ} (hs : 0 ≤ s) (h : s ≤ W) (hw : 1 ≤ W)
    (he : W^2 = 1+s^2) (hν : 0 ≤ ν) (hv : ν * W^3 ≤ 1/4) :
    (W⁻¹ + ν) * s ≤ 1 := by
  have hp : 0 < W := zero_lt_one.trans_le hw
  have hi := mul_le_mul_of_nonneg_left (mul_le_mul h (add_le_add h (le_refl W))
    (by positivity) hp.le) (mul_nonneg hν hp.le)
  rw [add_mul,← div_eq_inv_mul,← le_sub_iff_add_le,div_le_iff₀ hp]
  apply le_of_mul_le_mul_right _ (show 0 < s+W by positivity)
  linarith only [hv,hi,he]

theorem action_bound (D : SmoothInitialData M) (g : M → ℝ)
    (hν : 0 ≤ ν) (hv : ν * D.jangWeight u p ^ 3 ≤ 1/4) :
    |action D u ν g p| ≤ speed D g p := by
  have hw := D.jangWeight_pos u p
  have h := coefficient_bound (speed_nonneg D u p) (Gradient.weight_ge D u p)
    (Gradient.weight_one D u p) (Gradient.weight_sq D u p) hν hv
  have hi := Gradient.inner_bound D (D.gradient g p) (D.gradient u p)
  rw [D.gradient_pairing] at hi
  rw [action,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (D.jangWeight u p)⁻¹+ν)]
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (speed_nonneg _ _ _) h

theorem coefficient_lower {W s : ℝ} (h : s ≤ W) (hw : 1 ≤ W)
    (he : W^2 = 1+s^2) (hν : 0 ≤ ν) : s-1 ≤ (W⁻¹+ν)*s^2 := by
  have hp : 0 < W := zero_lt_one.trans_le hw
  rw [add_mul]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg hν (sq_nonneg _))
  rw [← div_eq_inv_mul,le_div_iff₀ hp]
  linarith only [he,mul_le_mul_of_nonneg_right h hp.le,hw]

theorem action_transition (D : SmoothInitialData M) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hu : C∞ u) (hν : 0 ≤ ν)
    (hc : deriv φ (u p) ∈ Icc (0:ℝ) C) :
    speed D (φ ∘ u) p - C ≤ action D u ν (φ ∘ u) p := by
  have h := coefficient_lower (Gradient.weight_ge D u p) (Gradient.weight_one D u p)
    (Gradient.weight_sq D u p) hν
  rw [speed_scalar D hφ hu,abs_of_nonneg hc.1,action,← D.gradient_pairing,
    D.gradient_smooth_scalar_comp hφ hu,map_smul,_root_.smul_apply,smul_eq_mul,
    ← D.tangentNorm_sq,speed]
  linarith only [mul_le_mul_of_nonneg_left h hc.1,hc.2]

theorem action_product (D : SmoothInitialData M) (u : M → ℝ) (ν : ℝ)
    (hη : C∞ η) (hv : C∞ v) (hf : C∞ f) (p : M) :
    action D u ν (fun x => η x * (v x - f x)) p =
      η p * (action D u ν v p - action D u ν f p) +
      (v p - f p) * action D u ν η p := by
  unfold action
  rw [mvfderiv_fun_mul (hη.mdifferentiableAt (by simp)) ((hv.sub hf).mdifferentiableAt (by simp)),
    mvfderiv_fun_sub (hv.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  simp only [add_apply,sub_apply,smul_apply,smul_eq_mul]
  ring

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
