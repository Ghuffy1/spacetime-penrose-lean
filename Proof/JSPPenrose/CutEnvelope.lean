import JSPPenrose.CutJointCluster
import JSPPenrose.CutJointLinear

/-! The actual lower area envelope for all mixed metric paths, with the compact joint limit family constructed in the original metric. -/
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


open Mixed Feasible

theorem envelope [ConnectedSpace X] (W : CompactExhaustion X)
    (hd : e.HasRequiredDecay d) (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (P : Potential e d) (u : X → ℝ) : AreaEnvelope P u (action d e W) := by
  let : CompactSpace (joint d e W) :=
    isCompact_iff_compactSpace.mp (compact d e W hb)
  have : Nonempty (joint d e W) := nonempty W hd hb
  have hk := hb.mono e.boundary_subset
  have : Nonempty (Filled e) := Filled.exists_filled hd hk
  intro B F
  obtain ⟨r,hr⟩ := exists_bound d B F
  have h₀ : Mixed.path B F 0 = d :=
    Directions.Conformal.initial (Polynomial.initial B.good.toFields) F.smooth
  have he : (fun s => (Mixed.path B F s).minimumSmoothEnclosingArea) =
      (fun s => JSPPenrose.minimumEnclosingArea (univ : Set (Filled e))
        (Filled.area (Mixed.path B F s))) :=
    funext fun _ => Filled.minimum _ hd hk
  rw [he]
  apply AreaChange.reduce (l:=fun p : Filled e => cutFirst d (delta B F) p.cut)
    univ_nonempty (fun p _ => p.cut.realArea_nonneg _) (action_cont d e W _)
  · intro ε hε
    filter_upwards [uniform_area d B F hr hε] with s hs p _
    rw [h₀]
    exact hs p.cut
  · refine ⟨6*r,?_⟩
    intro p _
    rw [h₀]
    exact (abs_le.mp (first_bound d B F hr p.cut)).1
  intro a ha
  rw [h₀,← Filled.minimum d hd hk]
  obtain ⟨b,hb'⟩ := F.bounded
  have ht : delta B F ∈ tests d := (tests d).add_mem
    (compact_test B.good.metric_reg B.good.metric_symm B.vanishes)
    (conformal_test d F.smooth hb')
  obtain ⟨δ,hδ,h⟩ := near (e:=e) (W:=W) (r:=a) ht hb ha
  exact ⟨δ,hδ,fun p _ => h p⟩

end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
