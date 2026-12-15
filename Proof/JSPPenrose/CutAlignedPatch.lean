import JSPPenrose.CutJointPatch
import JSPPenrose.CutJointChargeTest
import JSPPenrose.CutTiltIntegral

/-! Every smooth unit cutoff supported in a regular graph patch is aligned with its normal. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


variable {C : ClosedSurface X} {e : AsymptoticEnd X}
variable {R : EndEnclosure C ((𝓡∂ 3).boundary X) e}
    {U : Set X} {r : ℝ}

open scoped Classical


variable {p p' : Filled e} {P : ℕ → Filled e}
open Moments Moments.Parallel Moments.Velocity Moments.Velocity.AreaChange
open ContinuousLinearMap
variable {A L : Operator X} {M : ℝ}

open TopologicalSpace

namespace Joint

variable {s t : joint d e W}


lemma shrink (D : SmoothInitialData X) (hg : C∞ g) (hf : SmoothUnit f)
    (hc : HasCompactSupport f) (hr : ∀ x ∈ tsupport f, ∂₃ g x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ SmoothUnit (fun x => c * weight D g f x) ∧
      SmoothUnit (fun x => c * weight D g f x * speed D g x) := by
  have hw := weight_smooth D hg hf.1 hr
  have hwc : HasCompactSupport (weight D g f) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (weight_supp D g f)
  have h₀ (x : X) : 0 ≤ weight D g f x := div_nonneg (hf.2 x).1 (D.tangentNorm_nonneg _ _)
  obtain ⟨c,hc',_,h⟩ := rescale (η:=fun x => weight D g f x + f x)
    (hw.add hf.1) (hwc.add hc) (fun x => add_nonneg (h₀ x) (hf.2 x).1)
  have he : (fun x => c * weight D g f x * speed D g x) = fun x => c * f x := by
    funext x
    rw [mul_assoc,weight_speed D hr]
  refine ⟨c,hc',⟨contMDiff_const.mul hw,fun x => ?_⟩,?_⟩
  · exact ⟨mul_nonneg hc'.le (h₀ x),(mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (hf.2 x).1) hc'.le).trans (h x).2⟩
  rw [he]
  exact ⟨contMDiff_const.mul hf.1, fun x => ⟨mul_nonneg hc'.le (hf.2 x).1,
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (h₀ x)) hc'.le).trans (h x).2⟩⟩

lemma scale_defect (D : SmoothInitialData X) (p : Filled e)
    (hr : ∀ x ∈ tsupport f, ∂₃ g x ≠ 0) (c : ℝ) :
    read D p (fun x => c * weight D g f x * speed D g x) -
      signed D g (fun x => c * weight D g f x) p =
    c * (read D p f - signed D g (weight D g f) p) := by
  simp only [read,signed,mul_assoc,weight_speed D hr,integral_const_mul,mul_sub]

variable [ConnectedSpace X] {hb : ((𝓡∂ 3).boundary X).Nonempty}

theorem PatchAt.aligned (h : PatchAt hb t g U) (hf : SmoothUnit f) (hc : HasCompactSupport f)
    (ht : tsupport f ⊆ U) : Aligned t g f := by
  have hr := fun x hx => h.regular x (ht hx)
  obtain ⟨c,hc₀,hs,hw⟩ := shrink d h.smooth hf hc hr
  have hz : tsupport (fun x => c * weight d g f x) ⊆ tsupport f :=
    (tsupport_mul_subset_right (f:=fun _ => c)).trans (weight_supp d g f)
  have hcs := hc.of_isClosed_subset (isClosed_tsupport _) hz
  have ha := (tilt_limit hb t h.matches_level h.smooth hs hcs
    ((hz.trans ht).trans h.interior) (hz.trans ht) hw).const_mul c⁻¹
  rw [mul_zero] at ha
  refine ha.congr' (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [scale_defect d p hr,inv_mul_cancel_left₀ hc₀.ne']
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
