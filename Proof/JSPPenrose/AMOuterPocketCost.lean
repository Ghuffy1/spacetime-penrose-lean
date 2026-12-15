import JSPPenrose.AMOuterWallTrials
import JSPPenrose.CutSectionFit

/-! Testing an approaching enclosing transition against arbitrary scalar Green fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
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
variable {θ : M → ℝ}

theorem pocket_product (D : SmoothInitialData M) (hf : C∞ f) (hu : C∞ u) (x : M) :
    D.scalarGreenIntegrand F (fun y => (1-f y)*u y) x =
      (1-f x) * D.scalarGreenIntegrand F u x -
        u x * mvfderiv (I:=𝓡∂ 3) f x (D.gradient F x) := by
  have hv : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) (fun y => 1-f y) x :=
    mdifferentiableAt_const.sub (hf.mdifferentiable (by simp) x)
  rw [scalarGreenIntegrand,scalarGreenIntegrand,mvfderiv_fun_mul hv
    (hu.mdifferentiable (by simp) _),mvfderiv_fun_sub mdifferentiableAt_const
    (hf.mdifferentiable (by simp) _),mvfderiv_const]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    zero_sub,ContinuousLinearMap.neg_apply]
  ring

theorem pocket_field_compact (D : SmoothInitialData M) (F : M → ℝ)
    (hu : HasCompactSupport u) : HasCompactSupport (D.scalarGreenIntegrand F u) := by
  apply hu.of_isClosed_subset (isClosed_tsupport _)
  exact closure_minimal (fun x hx => Classical.byContradiction fun hn =>
    hx (D.scalarGreenIntegrand_eq_zero_of_notMem_tsupport F u hn)) (isClosed_tsupport _)

theorem pocket_estimate (e : AsymptoticEnd M) (hf : Admissible f) (hF : C∞ F)
    (hu : C∞ u) (hk : HasCompactSupport u) (he : SmoothUnit θ) (hc : HasCompactSupport θ)
    (hC : 0 ≤ C) (hb : ∀ x, |u x| * speed D F x ≤ C * θ x) :
    (∫ x, D.scalarGreenIntegrand F u x * (1-f x) ∂D.volume) ≤
      C * ((∫ x, speed D θ x * (1-f x) ∂D.volume) +
        (total D f - D.minimumSmoothEnclosingArea)) := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  let : SecondCountableTopology M := e.secondCountableTopology
  have ht := (obstacle_fill e D hf).green F u hF hu hk (subset_univ _)
  have ha := mul_le_mul_of_nonneg_left (fill_compare D hf he hc) hC
  rw [show (fun x => (1-f x) * speed D θ x) = fun x => speed D θ x * (1-f x) from
    funext fun x => mul_comm _ _] at ha
  apply le_trans _ ha
  have h₁ : Integrable (D.scalarGreenIntegrand F (fun y => (1-f y)*u y)) D.volume := (D.scalarGreenIntegrand_continuous hF
    (((contMDiff_const (c:=(1:ℝ))).sub hf.unit.1).mul hu)).integrable_of_hasCompactSupport
    (μ:=D.volume) (pocket_field_compact D F hk.mul_left)
  have h₂ : Integrable (fun x => θ x * speed D f x) D.volume := (he.1.continuous.mul (speed_cont D hf.unit.1)).integrable_of_hasCompactSupport
    (μ:=D.volume) hc.mul_right
  have h₃ : Integrable (fun x => D.scalarGreenIntegrand F u x * (1-f x)) D.volume := ((D.scalarGreenIntegrand_continuous hF hu).mul
    ((continuous_const (y:=(1:ℝ))).sub hf.unit.1.continuous)).integrable_of_hasCompactSupport
    (μ:=D.volume) (pocket_field_compact D F hk).mul_right
  rw [← integral_const_mul,← zero_add (∫ x, C * (θ x * speed D f x) ∂D.volume),← ht,
    ← integral_add h₁ (h₂.const_mul C)]
  apply integral_mono h₃ (h₁.add (h₂.const_mul C))
  intro x
  simp only [Pi.add_apply,pocket_product D hf.unit.1 hu]
  have hb' := Gradient.inner_bound D (D.gradient f x) (D.gradient F x)
  rw [D.gradient_pairing] at hb'
  have hl := mul_le_mul_of_nonneg_left hb' (abs_nonneg (u x))
  rw [← abs_mul] at hl
  have hr := mul_le_mul_of_nonneg_right (hb x) (speed_nonneg D f x)
  unfold speed at hr ⊢
  linarith only [hr,(le_abs_self _).trans hl]

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
