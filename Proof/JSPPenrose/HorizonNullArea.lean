import JSPPenrose.CutWallDomination
import JSPPenrose.CutSectionArea

/-! A joint minimizing cut of zero volume certifies that the boundary realizes the enclosing infimum. -/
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

lemma null_volume (h : d.volume (region hb t) = 0) (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun p : Filled e => ∫ x in p.region, f x ∂d.volume) (along t) (𝓝 0) := by
  have hp := volume_limit hb t hf hc
  rwa [Measure.restrict_eq_zero.mpr h,integral_zero_measure] at hp

lemma null_outer (h : d.volume (region hb t) = 0) (hg : BoundaryHeight d g)
    (he : SmoothUnit η) (hc : HasCompactSupport η) :
    Tendsto (signed d g η) (along t) (𝓝 (-wall d g η)) := by
  have h₁ : HasCompactSupport (d.scalarGreenIntegrand g η) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (green_support d g η)
  have ha := (null_volume h (d.scalarGreenIntegrand_continuous hg.smooth he.1) h₁).sub_const
    (wall d g η)
  rw [zero_sub] at ha
  apply ha.congr'
  refine Eventually.of_forall fun p => ?_
  change (∫ x in p.domain.region, d.scalarGreenIntegrand g η x ∂d.volume) - _ = _
  rw [weighted_green d p.domain hg.smooth he,wall,add_sub_cancel_right]
  rfl
lemma null_normal_limit (h : d.volume (region hb t) = 0) (hg : BoundaryHeight d g)
    (hf : C∞ f) (hp : ∀ x, 0 ≤ f x) (hc : HasCompactSupport f)
    (hr : ∀ x ∈ tsupport f, ∂₃ g x ≠ 0) :
    Tendsto (signed d g (weight d g f)) (along t) (𝓝 (wallRead d f)) := by
  have hwc : HasCompactSupport (weight d g f) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (weight_supp d g f)
  have h₀ (x : X) : 0 ≤ weight d g f x := div_nonneg (hp x) (d.tangentNorm_nonneg _ _)
  obtain ⟨c,hc',hs⟩ := rescale (weight_smooth d hg.smooth hf hr) hwc h₀
  have ha := (null_outer h hg hs hwc.mul_left).const_mul c⁻¹
  have he : wall d g (fun x => c * weight d g f x) = c * wall d g (weight d g f) := by
    simp only [wall,mul_assoc,integral_const_mul]
  rw [he,← mul_neg,inv_mul_cancel_left₀ hc'.ne',weight_wall hg] at ha
  refine ha.congr' (Eventually.of_forall fun p => ?_)
  simp only [signed,mul_assoc,integral_const_mul,inv_mul_cancel_left₀ hc'.ne']


theorem of_null (h : d.volume (region hb t) = 0) : AtWall hb t := by
  refine ⟨h,le_antisymm ?_ ?_⟩
  · rw [minimumSmoothEnclosingArea_eq_previous]
    refine d.minimumEnclosingArea_le_boundary.trans_eq ?_
    exact congrArg ENNReal.toReal (d.boundarySurface.area_eq d)
  obtain ⟨g,hg⟩ := boundary_height d
  obtain ⟨f,hf,hc,hr,h₁⟩ := collar_test e hg d.compact_boundary
    (fun z hz => hg.regular ⟨z,hz⟩)
  have hp := fun x => (hf.2 x).1
  have he : wallRead d f = d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X) := by
    rw [wallRead]
    calc
      _ = ∫ _ in (𝓡∂ 3).boundary X, (1:ℝ) ∂d.surfaceAreaMeasure :=
        setIntegral_congr_fun d.compact_boundary.measurableSet (fun y hy => h₁ y (Or.inl hy))
      _ = _ := by simp
  rw [← he]
  exact le_of_tendsto_of_tendsto (null_normal_limit h hg hf.1 hp hc hr)
    (area_limit t) (Eventually.of_forall fun p =>
      (weighted_bound d p hg.smooth hf.1 hp hr).trans (read_upper d p hf))

end Joint
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
