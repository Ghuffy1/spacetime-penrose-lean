import JSPPenrose.CutPatchTest
import JSPPenrose.CutInteriorLocal

/-! The joint first variations represent the normal trace of the limiting surface on every interior test. -/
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


variable [ConnectedSpace X] (hb : ((𝓡∂ 3).boundary X).Nonempty)

open Separation

lemma add_tested (t : joint d e W) (hf : InteriorTest f) (hg : InteriorTest g)
    (h : Tested hb t f) (k : Tested hb t g) : Tested hb t (f + g) := by
  have he : Dust.halfMetric d (f+g) = Dust.halfMetric d f + Dust.halfMetric d g := by
    funext x
    simp only [Dust.halfMetric,Pi.add_apply,add_smul]
  unfold Tested at *
  rw [he,map_add,Pi.add_apply,h,k,← integral_add (trace_int hb t hf) (trace_int hb t hg)]
  simp only [Pi.add_apply,add_mul]

lemma zero_tested (t : joint d e W) : Tested hb t 0 := by
  have he : Dust.halfMetric d 0 = 0 := by
    funext x
    simp only [Dust.halfMetric,Pi.zero_apply,zero_smul]
  simp only [Tested,he,map_zero,Pi.zero_apply,zero_mul,integral_zero]

theorem tested (t : joint d e W) (hf : InteriorTest f) : Tested hb t f :=
  interior_local (L:=Tested hb t) (zero_tested hb t)
    (fun _ _ => add_tested hb t) (locally_tested hb t) hf

theorem representation (d : SmoothInitialData X) (e : AsymptoticEnd X)
    (W : CompactExhaustion X) (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (f : X → ℝ) (hf : InteriorTest f) :
    action d e W (Dust.halfMetric d f) = (area d e W hb).normal f := by
  funext t
  exact (tested hb t hf).trans (normal_eq hb t hf).symm
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
