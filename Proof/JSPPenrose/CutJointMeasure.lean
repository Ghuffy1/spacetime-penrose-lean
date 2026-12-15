import JSPPenrose.CutJointWeak
import JSPPenrose.CutJointRegion

/-! The limiting area measure exists on the original exterior and satisfies the localized comparison with zero area excess. -/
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


open scoped CompactlySupported

abbrev pathFilter (t : joint d e W) : Filter (Filled e) := ↑(direction t)

instance ne_pathFilter (t : joint d e W) : (pathFilter t).NeBot :=
  inferInstanceAs (NeBot (direction t : Filter (Filled e)))

local instance lcX : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)

def μ (t : joint d e W) : Measure X := RealRMK.rieszMeasure (functional t)

instance reg_μ (t : joint d e W) : (μ t).Regular :=
  RealRMK.regular_rieszMeasure (functional t)

lemma weak (t : joint d e W) (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun p => read d p f) (pathFilter t) (𝓝 (∫ x, f x ∂μ t)) := by
  let F : C_c(X,ℝ) := ⟨⟨f,hf⟩,hc⟩
  have he : (∫ x, f x ∂μ t) = limitRead t F := RealRMK.integral_rieszMeasure (functional t) F
  rw [he]
  exact read_lim t F

lemma integrable_μ (t : joint d e W) (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable f (μ t) := hf.integrable_of_hasCompactSupport hc

variable [ConnectedSpace X] (hb : ((𝓡∂ 3).boundary X).Nonempty)

theorem comparison (t : joint d e W) (he : SmoothUnit η) (hc : HasCompactSupport η)
    (hi : tsupport η ⊆ (𝓡∂ 3).interior X) (hv : SmoothUnit v) :
    (∫ x, η x ∂μ t) ≤ energy d η v + gapTerm d η v (region hb t) := by
  have ha := ((gap_limit hb t he hc hv).const_add (energy d η v)).add
    ((area_limit t).sub_const d.minimumSmoothEnclosingArea)
  rw [sub_self,add_zero] at ha
  exact le_of_tendsto_of_tendsto (weak t he.1.continuous hc) (ha.mono_left (finer t))
    (Eventually.of_forall fun p => p.test d hb he hc hi hv)
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
