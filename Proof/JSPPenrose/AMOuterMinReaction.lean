import JSPPenrose.AMOuterMinRamp

/-! Lower bound for a weighted binary fidelity term absorbing the cutoff derivative. -/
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

section
variable {x y z i v f a b w t : ℝ}

theorem fidelity_scalar (hi : i = 0 ∨ i = 1)
    (hv : v ∈ Icc (0:ℝ) 1) (hf : f ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) :
    |v-i| - (|f-i| + 2*|a-i|) ≤ (1-2*a)*(v-f) := by
  have h : |v-i| = (1-2*i)*(v-i) := by
    rcases hi with rfl|rfl
    · rw [sub_zero,abs_of_nonneg hv.1]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hv.2)]; ring
  have h₁ : (1-2*a)*(f-i) ≤ |f-i| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith [ha.1,ha.2]))
  have h₂ : (a-i)*(v-i) ≤ |a-i| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (unit_gap hv
      (by rcases hi with rfl|rfl <;> exact ⟨by norm_num,by norm_num⟩))
  rw [h]
  linarith only [h₁,h₂]

theorem weighted_fidelity (hi : i = 0 ∨ i = 1)
    (hv : v ∈ Icc (0:ℝ) 1) (hf : f ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (2:ℝ) 3) (hw : w ∈ Icc (0:ℝ) B) :
    2*x*w*|v-i| - 3*B*(|f-i|+2*|a-i|) ≤ x*y*w*(1-2*a)*(v-f) := by
  have h : 2*x*w ≤ x*y*w := by
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy.1 hx.1) hw.1
  have h' : x*y*w ≤ 3*B := mul_le_mul
    ((mul_le_of_le_one_left (zero_le_two.trans hy.1) hx.2).trans hy.2)
    hw.2 hw.1 (by norm_num)
  rw [mul_assoc (x*y*w)]
  exact (sub_le_sub (mul_le_mul_of_nonneg_right h (abs_nonneg _))
    (mul_le_mul_of_nonneg_right h' (by positivity))).trans
      (by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (fidelity_scalar hi hv hf ha)
            ((mul_nonneg (mul_nonneg zero_le_two hx.1) hw.1).trans h))

theorem cutoff_trade (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) C)
    (hL : 0 < L) (hv : v ∈ Icc (0:ℝ) 1) (hi : i = 0 ∨ i = 1) (f : ℝ) :
    2*(2*x*z)*|v-f| ≤ 2*(x*x)*(L*z^2)*|v-i| + 2/L + 4*C*|f-i| := by
  have h : 2*(2*x*z) ≤ 2*(x*x)*(L*z^2)+2/L := by
    apply le_of_mul_le_mul_right _ hL
    rw [add_mul,div_mul_cancel₀ _ hL.ne']
    nlinarith only [sq_nonneg (L*x*z-1)]
  have ht : 2*(2*x*z) ≤ 4*C := by
    linarith only [(mul_le_of_le_one_left hz.1 hx.2).trans hz.2]
  have hv' := unit_gap hv (show i ∈ Icc (0:ℝ) 1 by
    rcases hi with rfl|rfl <;> exact ⟨by norm_num,by norm_num⟩)
  refine (mul_le_mul_of_nonneg_left (abs_sub_le v i f)
    (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg zero_le_two hx.1) hz.1))).trans ?_
  rw [abs_sub_comm i f,mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans ?_)
    (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hv')

end

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
