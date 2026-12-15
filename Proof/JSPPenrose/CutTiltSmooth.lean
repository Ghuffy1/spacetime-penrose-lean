import JSPPenrose.CutTiltNormal
import JSPPenrose.AMOuterMinBasic

/-! Continuity of the localized normal variation and smoothness of its calibration multiplier. -/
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


open Twist SmoothInitialData SmoothFlow FiberBundle Module
local notation "SD" => ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

lemma speed_at (D : SmoothInitialData X) (hg : C∞ g) (hr : ∂₃ g x ≠ 0) :
    SD (speed D g) x := by
  have h : 0 < speed D g x := D.gradient_norm_pos hr
  have hs : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ Real.sqrt (speed D g x ^ 2) :=
    (Real.contDiffAt_sqrt (ne_of_gt (pow_pos h _))).contMDiffAt
  exact (hs.comp x ((speed_pow_smooth D hg) x)).congr_of_eventuallyEq
    (Eventually.of_forall fun y => (Real.sqrt_sq (speed_nonneg D g y)).symm)

omit [T2Space X] in
lemma weight_supp (D : SmoothInitialData X) (g f : X → ℝ) :
    tsupport (weight D g f) ⊆ tsupport f := by
  apply closure_mono
  intro x hx ha
  exact hx (by rw [weight,show f x = 0 from ha,zero_div])

lemma weight_smooth (D : SmoothInitialData X) (hg : C∞ g) (hf : C∞ f)
    (hr : ∀ x ∈ tsupport f, ∂₃ g x ≠ 0) : C∞ (weight D g f) := by
  intro x
  by_cases hx : x ∈ tsupport f
  · have hp : 0 < speed D g x := D.gradient_norm_pos (hr x hx)
    exact (hf x).div₀ (speed_at D hg (hr x hx)) hp.ne'
  apply (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
  exact image_eq_zero_of_notMem_tsupport (mt (fun h => weight_supp D g f h) hy)

omit [T2Space X] in
lemma weight_speed (D : SmoothInitialData X) (hr : ∀ x ∈ tsupport f, ∂₃ g x ≠ 0) (x : X) :
    weight D g f x * speed D g x = f x := by
  by_cases hx : x ∈ tsupport f
  · exact div_mul_cancel₀ _ (D.gradient_norm_pos (hr x hx)).ne'
  simp [weight,image_eq_zero_of_notMem_tsupport hx]

lemma onLevel_cont (D : SmoothInitialData X) (ha : SmoothOp A) (hg : C∞ g) (hf : Continuous f)
    (hr : ∀ x ∈ tsupport f, ∂₃ g x ≠ 0) : Continuous (onLevel D A g f) := by
  have hv : Regular (D.gradient g) := fun y => D.gradient_smooth (hg y)
  have hp := (pair_reg D (ha _ hv) hv).continuous
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport f
  · have h₀ : 0 < speed D g x := D.gradient_norm_pos (hr x hx)
    have hi := (speed_cont D hg).continuousAt.inv₀ h₀.ne'
    have hs := hf.continuousAt.mul ((trace_reg D ha).continuous.continuousAt.sub
      (hi.mul (hi.mul hp.continuousAt)))
    apply hs.congr
    filter_upwards with y
    simp only [onLevel,rateAt,SmoothInitialData.unitGradient,map_smul,smul_apply,smul_eq_mul,
      Pi.mul_apply,Pi.sub_apply,Pi.inv_apply,pair,applyField,speed]
  apply (continuousAt_const (y:=(0:ℝ))).congr
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
  simp [onLevel,image_eq_zero_of_notMem_tsupport (show y ∉ tsupport f from hy)]

omit [T2Space X] in
lemma onLevel_compact (D : SmoothInitialData X) (A : Operator X) (g : X → ℝ)
    (hc : HasCompactSupport f) : HasCompactSupport (onLevel D A g f) :=
  hc.mul_right
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
