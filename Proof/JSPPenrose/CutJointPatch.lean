import JSPPenrose.CutJointCalibration
import JSPPenrose.AMOuterMinJoint

/-! Interior charts of a joint limit and identification of its common trace on the zero level. -/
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

omit [ConnectedSpace X] in
lemma regular_near (D : SmoothInitialData X) (hg : C∞ g) (hx : ∂₃ g x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∂₃ g y ≠ 0 := by
  have hp : 0 < speed D g x := D.gradient_norm_pos hx
  filter_upwards [(speed_cont D hg).continuousAt.eventually (lt_mem_nhds hp)] with y hy
  intro hn
  have hz := (D.gradient_eq_zero_iff _ _).mpr hn
  exact (show 0 < speed D g y from hy).ne' (by rw [speed,hz,D.tangentNorm_zero])

structure PatchAt (t : joint d e W) (g : X → ℝ) (U : Set X) : Prop where
  opened : IsOpen U
  interior : U ⊆ (𝓡∂ 3).interior X
  smooth : C∞ g
  regular : ∀ y ∈ U, ∂₃ g y ≠ 0
  matches_level : Level.Matches d (region hb t) g U
  trace : ∀ y ∈ U, y ∈ (jointTrace d e W hb).surface t →
    (jointTrace d e W hb).trace t y = d.levelTensorTrace g y

theorem patch_at (t : joint d e W) (hi : (𝓡∂ 3).IsInteriorPoint x)
    (hs : x ∈ (jointTrace d e W hb).surface t) :
    ∃ (g : X → ℝ) (U : Set X), PatchAt hb t g U ∧ x ∈ U ∧ g x = 0 := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  obtain ⟨g,hg⟩ := jointTrace_interface hb t hi hs
  obtain ⟨V,hv,ho,ha⟩ := hg.representative (measurable hb t)
  have hv' := ((𝓡∂ 3).isOpen_interior (n:=∞) (by simp)).mem_nhds hi
  obtain ⟨U,hu,hU,hx⟩ := mem_nhds_iff.mp (inter_mem hv (inter_mem hv'
    (inter_mem (regular_near d hg.smooth hg.regular) hg.level)))
  refine ⟨g,U,⟨hU,fun _ h => (hu h).2.1,hg.smooth,fun _ h => (hu h).2.2.1,?_,?_⟩,hx,hg.zero⟩
  · filter_upwards [(ae_restrict_iff' ho.measurableSet).mp ha] with y hy h
    exact hy (hu h).1
  intro y hy h
  have hm := (hu hy).2.1
  have hz := (hu hy).2.2.2.mp ((jointTrace_interior hb t hm).mp h)
  exact jointTrace_ae hb t hm h hg.smooth (hu hy).2.2.1 hz (ho.mem_nhds (hu hy).1) ho ha
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
