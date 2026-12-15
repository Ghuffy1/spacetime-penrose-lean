import JSPPenrose.AMOuterMinBasic
import JSPPenrose.BendCutoff

/-! A bounded monotone scalar transition in the graph height coordinate. -/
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

def ramp (α t : ℝ) := Real.smoothTransition (α*t + 1/2)

theorem ramp_smooth (α : ℝ) : ContDiff ℝ ∞ (ramp α) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)

theorem ramp_unit (α t : ℝ) : ramp α t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem ramp_admissible (α : ℝ) (hu : C∞ u) : SmoothUnit (ramp α ∘ u) :=
  ⟨(ramp_smooth α).contMDiff.comp hu,fun x => ramp_unit _ _⟩

theorem ramp_slope (hα : 0 < α) (hB : ∀ t, |deriv Real.smoothTransition t| ≤ B) (t : ℝ) :
    deriv (ramp α) t ∈ Icc (0:ℝ) (B*α) := by
  refine ⟨Monotone.deriv_nonneg (fun x y h => Real.smoothTransition.monotone
    (add_le_add_left (mul_le_mul_of_nonneg_left h hα.le) _)),?_⟩
  have h := ((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp) (α*t + 1/2)).hasDerivAt
  have ht : HasDerivAt (fun x => α*x + 1/2) α t := by
    simpa using ((hasDerivAt_id' t).const_mul α).add_const (1/2)
  have hd : deriv (ramp α) t = deriv Real.smoothTransition (α*t + 1/2) * α :=
    (h.comp t ht).deriv
  rw [hd]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hB _)) hα.le

theorem unit_gap {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |x-y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem ramp_capillary {t x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hα : 0 < α) (hm : 0 < m) (hβ : 0 < β) (hb : m ≤ α * β) :
    -β ≤ m*t*(ramp α t-x) := by
  by_cases hl : t ≤ -1 / α
  · have h : ramp α t = 0 := Real.smoothTransition.zero_of_nonpos
      (by linarith [(le_div_iff₀ hα).mp hl])
    rw [h,zero_sub,mul_neg]
    apply (neg_nonpos.mpr hβ.le).trans
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hm.le (hl.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le))) hx.1)
  by_cases hr : 1 / α ≤ t
  · have h : ramp α t = 1 := Real.smoothTransition.one_of_one_le
      (by linarith [(div_le_iff₀ hα).mp hr])
    rw [h]
    exact (neg_nonpos.mpr hβ.le).trans
      (mul_nonneg (mul_nonneg hm.le ((by positivity : (0:ℝ) ≤ 1/α).trans hr)) (sub_nonneg.mpr hx.2))
  have ht : |t| ≤ 1 / α :=
    abs_le.mpr ⟨by rw [← neg_div]; exact (lt_of_not_ge hl).le,(lt_of_not_ge hr).le⟩
  suffices h : |m*t*(ramp α t-x)| ≤ β from (abs_le.mp h).1
  rw [abs_mul,abs_mul,abs_of_pos hm]
  exact (mul_le_of_le_one_right (by positivity) (unit_gap (ramp_unit _ _) hx)).trans
    ((mul_le_mul_of_nonneg_left ht hm.le).trans
      (by rw [← mul_div_assoc,mul_one,div_le_iff₀ hα,mul_comm]; exact hb))

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
