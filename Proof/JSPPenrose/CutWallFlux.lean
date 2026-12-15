import JSPPenrose.CutAtWall

/-! Convergence of the weighted normal flux to the physical wall integral for a zero-volume record. -/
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


variable [ConnectedSpace X] {hb : ((𝓡∂ 3).boundary X).Nonempty}

open SmoothInitialData

def wallRead (d : SmoothInitialData X) (f : X → ℝ) :=
  ∫ x in ((𝓡∂ 3).boundary X), f x ∂d.surfaceAreaMeasure

lemma AtWall.outer (h : AtWall hb t) (hg : BoundaryHeight d g)
    (he : SmoothUnit η) (hc : HasCompactSupport η) :
    Tendsto (signed d g η) (along t) (𝓝 (-wall d g η)) := by
  have h₁ : HasCompactSupport (d.scalarGreenIntegrand g η) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (green_support d g η)
  have ha := (h.volume (d.scalarGreenIntegrand_continuous hg.smooth he.1) h₁).sub_const
    (wall d g η)
  rw [zero_sub] at ha
  apply ha.congr'
  refine Eventually.of_forall fun p => ?_
  change (∫ x in p.domain.region, d.scalarGreenIntegrand g η x ∂d.volume) - _ = _
  rw [weighted_green d p.domain hg.smooth he,wall,add_sub_cancel_right]
  rfl

omit [ConnectedSpace X] in
lemma weight_wall (hg : BoundaryHeight d g) (f : X → ℝ) :
    -wall d g (weight d g f) = wallRead d f := by
  rw [wall,wallRead,← integral_neg]
  refine setIntegral_congr_fun d.compact_boundary.measurableSet ?_
  intro x hx
  dsimp only
  rw [normal_wall hg hx,weight,mul_neg,neg_neg,div_mul_cancel₀]
  exact (d.gradient_norm_pos (hg.regular ⟨x,hx⟩)).ne'

lemma AtWall.normal_limit (h : AtWall hb t) (hg : BoundaryHeight d g)
    (hf : C∞ f) (hp : ∀ x, 0 ≤ f x) (hc : HasCompactSupport f)
    (hr : ∀ x ∈ tsupport f, ∂₃ g x ≠ 0) :
    Tendsto (signed d g (weight d g f)) (along t) (𝓝 (wallRead d f)) := by
  have hwc : HasCompactSupport (weight d g f) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (weight_supp d g f)
  have h₀ (x : X) : 0 ≤ weight d g f x := div_nonneg (hp x) (d.tangentNorm_nonneg _ _)
  obtain ⟨c,hc',hs⟩ := rescale (weight_smooth d hg.smooth hf hr) hwc h₀
  have ha := (h.outer hg hs hwc.mul_left).const_mul c⁻¹
  have he : wall d g (fun x => c * weight d g f x) = c * wall d g (weight d g f) := by
    simp only [wall,mul_assoc,integral_const_mul]
  rw [he,← mul_neg,inv_mul_cancel_left₀ hc'.ne',weight_wall hg] at ha
  refine ha.congr' (Eventually.of_forall fun p => ?_)
  simp only [signed,mul_assoc,integral_const_mul,inv_mul_cancel_left₀ hc'.ne']
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
