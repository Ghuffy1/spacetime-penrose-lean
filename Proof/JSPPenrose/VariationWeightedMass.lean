import JSPPenrose.VariationFullPair
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The positive active functional gives a finite volume integral of the weighted lapse. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

variable {φ ψ : Slots d → ℝ} {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}


namespace Interior
variable (H : Interior w M R)
include H

lemma weighted_cut (hw : C∞ w) (hf : InteriorTest f) (hr : ∀ x, f x ∈ Icc 0 1) :
    (∫ x, f x * (R.u x * w x) ∂d.volume) ≤ M.mass := by
  have hp : smoothCovector (fun x : X => (0 : SpatialTangent x →L[ℝ] ℝ)) :=
    fun _ _ => contMDiff_const
  obtain ⟨hb,he⟩ := H.law w _ hw hp f hf
  simp only [zero_apply,add_zero] at he
  rw [← he,Separation.State.mass]
  apply M.mono hb (Separation.constant 1)
  intro z
  cases z with
  | none => exact zero_le_one
  | some y =>
    simp only [test,zero_apply,add_zero,mul_div_cancel_right₀ _ (H.weight y.base).ne']
    exact (hr y.base).2

theorem weighted (e : AsymptoticEnd X) (hw : C∞ w) :
    Integrable (fun x => R.u x * w x) d.volume := by
  obtain ⟨F,hf,hr,_,he⟩ := exhaust e d isCompact_empty (empty_subset _)
  let S (n : ℕ) := {x | F n x = 1}
  have hs (n : ℕ) : MeasurableSet (S n) :=
    (isClosed_eq (hf n).1.continuous continuous_const).measurableSet
  have hc : AECover d.volume atTop S := ⟨he,hs⟩
  let g := fun x => R.u x * w x
  have hi (n : ℕ) : Integrable (fun x => F n x * g x) d.volume :=
    local_integrable d (hf n) (R.lapse.mul hw).continuous
  have ha (n : ℕ) : (fun x => F n x * g x) =ᵐ[d.volume.restrict (S n)] g := by
    filter_upwards [ae_restrict_mem (hs n)] with x hx
    rw [show F n x = 1 from hx,one_mul]
  refine hc.integrable_of_integral_norm_bounded M.mass (fun n => (hi n).integrableOn.congr (ha n)) ?_
  refine Eventually.of_forall fun n => ?_
  have hn (x : X) : 0 ≤ F n x * g x := mul_nonneg (hr n x).1 (mul_nonneg (H.lapse x) (H.weight x).le)
  have hq : (fun x => ‖g x‖) =ᵐ[d.volume.restrict (S n)] (fun x => F n x * g x) := by
    filter_upwards [ha n] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hx ▸ hn x)]
    exact hx.symm
  exact (integral_congr_ae hq).trans_le ((setIntegral_le_integral (hi n) (ae_of_all _ hn)).trans
    (H.weighted_cut hw (hf n) (hr n)))

end Interior
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
