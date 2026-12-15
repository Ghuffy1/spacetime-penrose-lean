import JSPPenrose.CutJoint

/-! Linear and continuous first-variation coordinates on the space of joint limits. -/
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


def action (d : SmoothInitialData X) (e : AsymptoticEnd X) (W : CompactExhaustion X) :
    Operator X →ₗ[ℝ] joint d e W → ℝ where
  toFun A t := t.val.2 A
  map_add' A L := by
    funext t
    exact tendsto_nhds_unique (test_limit t (A+L))
      (((test_limit t A).add (test_limit t L)).congr'
        (Eventually.of_forall fun p => (map_add (response d p) A L).symm))
  map_smul' a A := by
    funext t
    exact tendsto_nhds_unique (test_limit t (a • A))
      (((test_limit t A).const_smul a).congr'
        (Eventually.of_forall fun p => (map_smul (response d p) a A).symm))

lemma action_cont (d : SmoothInitialData X) (e : AsymptoticEnd X) (W : CompactExhaustion X)
    (A : Operator X) : Continuous (action d e W A) :=
  (continuous_apply A).comp (continuous_snd.comp continuous_subtype_val)

lemma regular (d : SmoothInitialData X) (e : AsymptoticEnd X) (W : CompactExhaustion X) :
    Mixed.RegularArea (action d e W) :=
  fun A _ => action_cont d e W A

lemma projection (t : joint d e W) (A : Operator X) :
    action d e W A t = action d e W (project d A) t := by
  apply tendsto_nhds_unique (test_limit t A)
  exact (test_value t (project_mem d A))

end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
