import JSPPenrose.CutJointMeasure
import JSPPenrose.CutLevelBalance
import JSPPenrose.CutLevelMatch

/-! The area measure saturates the signed gradient flux on every smooth interior sublevel patch. -/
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


lemma flux_bound (D : SmoothInitialData X) (p : Filled e) (g : X → ℝ)
    (hx : x ∈ p.cut.carrier) : |flux D p.domain g x| ≤ speed D g x := by
  rw [← Real.norm_eq_abs]
  exact D.norm_derivative_le_gradientNorm g x _
    (D.tangentNorm_surfaceNormalExtension_of_mem p.cut (p.domain.outwardNormal D) hx).le

lemma signed_bound (D : SmoothInitialData X) (p : Filled e)
    (hg : C∞ g) (he : SmoothUnit η) :
    signed D g η p ≤ read D p (fun x => η x * speed D g x) := by
  have h : IntegrableOn (flux D p.domain g) p.cut.carrier D.surfaceAreaMeasure :=
    D.closedSurface_normalDerivative_integrable p.cut (p.domain.outwardNormal D) g hg
  refine integral_mono_ae (integrable_left he h)
    (integrable_cut D p.cut (he.1.continuous.mul (speed_cont D hg))) ?_
  filter_upwards [ae_restrict_mem p.cut.isClosed.measurableSet] with x hx
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (flux_bound D p g hx)) (he.2 x).1

open Level
variable [ConnectedSpace X] (hb : ((𝓡∂ 3).boundary X).Nonempty)

lemma signed_le (t : joint d e W) (hg : C∞ g) (he : SmoothUnit η)
    (hc : HasCompactSupport η) (hi : tsupport η ⊆ (𝓡∂ 3).interior X) :
    (∫ x in region hb t, d.scalarGreenIntegrand g η x ∂d.volume) ≤
      ∫ x, η x * speed d g x ∂μ t :=
  le_of_tendsto_of_tendsto ((flux_limit hb t hg he hc hi).mono_left (finer t))
    (weak t (f:=fun x => η x * speed d g x) (he.1.continuous.mul (speed_cont d hg)) hc.mul_right)
    (Eventually.of_forall fun p => signed_bound d p hg he)

theorem calibrated (t : joint d e W) (h : Matches d (region hb t) g U)
    (hg : C∞ g) (he : SmoothUnit η) (hc : HasCompactSupport η)
    (hi : tsupport η ⊆ (𝓡∂ 3).interior X) (ht : tsupport η ⊆ U)
    (hw : SmoothUnit (fun x => η x * speed d g x)) :
    (∫ x, η x * speed d g x ∂μ t) =
      ∫ x in region hb t, d.scalarGreenIntegrand g η x ∂d.volume := by
  refine le_antisymm ?_ (signed_le hb t hg he hc hi)
  have hs : tsupport (fun x => η x * speed d g x) ⊆ tsupport η := tsupport_mul_subset_left
  have ha := (Level.limit e d hg he.1 hc hi).add
    (h.mismatch hg hw.1 hc.mul_right (hs.trans ht))
  rw [add_zero,h.green (measurable hb t) hg ht] at ha
  exact ge_of_tendsto ha (Eventually.of_forall fun n =>
    comparison hb t hw hc.mul_right (hs.trans hi) (Level.unit hg n))

theorem tilt_limit (t : joint d e W) (h : Matches d (region hb t) g U)
    (hg : C∞ g) (he : SmoothUnit η) (hc : HasCompactSupport η)
    (hi : tsupport η ⊆ (𝓡∂ 3).interior X) (ht : tsupport η ⊆ U)
    (hw : SmoothUnit (fun x => η x * speed d g x)) :
    Tendsto (fun p => read d p (fun x => η x * speed d g x) - signed d g η p)
      (pathFilter t) (𝓝 0) := by
  have ha := (weak t hw.1.continuous hc.mul_right).sub
    ((flux_limit hb t hg he hc hi).mono_left (finer t))
  rwa [calibrated hb t h hg he hc hi ht hw,sub_self] at ha
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
