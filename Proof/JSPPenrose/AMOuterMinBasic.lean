import JSPPenrose.AMOuterMinimum
import JSPPenrose.AMOuterBarrierShift
import JSPPenrose.IntrinsicGeneratorComposition
import JSPPenrose.CompactDefiningGradientBounds

/-! Scalar speed and its localized square cutoff. -/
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

theorem speed_nonneg (D : SmoothInitialData M) (u : M → ℝ) (p : M) : 0 ≤ speed D u p :=
  D.tangentNorm_nonneg _ _

theorem speed_cont (D : SmoothInitialData M) (hu : C∞ u) : Continuous (speed D u) :=
  D.defining_gradient_norm_continuous _ hu

theorem speed_zero (D : SmoothInitialData M)
    (h : u =ᶠ[𝓝 p] fun _ => α) : speed D u p = 0 := by
  have hd : mvfderiv (I:=𝓡∂ 3) u p = 0 := by
    rw [mvfderiv_eq_of_eventuallyEq h,mvfderiv_const]
  simp [speed,(D.gradient_eq_zero_iff _ _).mpr hd,tangentNorm]

theorem speed_scalar (D : SmoothInitialData M) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hu : C∞ u) (p : M) :
    speed D (φ ∘ u) p = |deriv φ (u p)| * speed D u p := by
  rw [speed,D.gradient_smooth_scalar_comp hφ hu,D.tangentNorm_smul,speed]

theorem speed_pow_smooth (D : SmoothInitialData M) (hu : C∞ u) :
    C∞ (fun x => speed D u x ^ 2) := by
  have h := (contMDiff_const (c:=(2:ℝ))).mul (D.gradientEnergy_smooth u hu)
  refine h.congr fun z => ?_
  rw [speed,D.tangentNorm_sq,Pi.mul_apply]
  unfold gradientEnergy
  ring

def cutoff (ψ : M → ℝ) (x : M) : ℝ := ψ x * ψ x

theorem cutoff_unit (hψ : SmoothUnit ψ) : SmoothUnit (cutoff ψ) :=
  ⟨hψ.1.mul hψ.1,fun x => ⟨mul_self_nonneg _,(mul_le_of_le_one_right (hψ.2 x).1 (hψ.2 x).2).trans (hψ.2 x).2⟩⟩

theorem cutoff_support (ψ : M → ℝ) : tsupport (cutoff ψ) ⊆ tsupport ψ :=
  tsupport_mul_subset_left

theorem speed_cutoff (D : SmoothInitialData M) (hψ : SmoothUnit ψ) (p : M) :
    speed D (cutoff ψ) p = 2 * ψ p * speed D ψ p := by
  have hg : D.gradient (cutoff ψ) p = (2 * ψ p) • D.gradient ψ p := by
    unfold cutoff
    rw [D.gradient_mul _ _ p (hψ.1.mdifferentiableAt (by simp))
      (hψ.1.mdifferentiableAt (by simp)),two_mul,add_smul]
  rw [speed,hg,D.tangentNorm_smul,abs_of_nonneg (mul_nonneg two_pos.le (hψ.2 p).1),speed]

def mark (E : Set M) : M → ℝ := E.indicator (fun _ => 1)

theorem mark_binary (E : Set M) (p : M) : mark E p = 0 ∨ mark E p = 1 := by
  by_cases h : p ∈ E <;> simp [mark,h]

theorem mark_measurable (h : MeasurableSet E) : Measurable (mark E) :=
  measurable_const.indicator h

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
