import JSPPenrose.VelocityLevel

/-! Locality of the spatially differentiated parameter limits. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Velocity
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000

open Feasible Parallel ContinuousLinearMap
variable {n : ℕ} {F G : ℝ → X → ℝ} {a b c : X → ℝ}
local notation "SD" => ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

omit [T2Space X]

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma along_eq (V : SpatialVectorField X) (h : a =ᶠ[𝓝 x] b) :
    along V a x = along V b x := by
  rw [along,along,mvfderiv_eq_of_eventuallyEq h]

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma Base.local_eq (h : Base x F a) (he : ∀ᶠ y in 𝓝 x, ∀ t, F t y = G t y)
    (ha : a =ᶠ[𝓝 x] b) : Base x G b := by
  refine ⟨?_,(h.derivative.local_eq (he.mono (fun _ k => k 0))
    ((tendsto_snd.eventually he).mono (fun p k => k p.1))).congr ha.self_of_nhds⟩
  filter_upwards [h.reg,eventually_eventually_nhds.mpr he,eventually_eventually_nhds.mpr ha]
    with y hy hk hj
  exact ⟨hy.1.congr_of_eventuallyEq (EventuallyEq.symm hj),
    fun t => (hy.2 t).congr_of_eventuallyEq (hk.mono fun _ h => (h t).symm)⟩

lemma Level.local_eq (h : Level x n F a) (he : ∀ᶠ y in 𝓝 x, ∀ t, F t y = G t y)
    (ha : a =ᶠ[𝓝 x] b) : Level x n G b := by
  induction n generalizing F G a b with
  | zero => exact h.base.local_eq he ha
  | succ n ih =>
    refine ⟨h.base.local_eq he ha,?_⟩
    intro V hv
    apply ih (h.step hv)
    · filter_upwards [eventually_eventually_nhds.mpr he] with y hy t
      exact along_eq V (hy.mono (fun _ h => h t))
    filter_upwards [eventually_eventually_nhds.mpr ha] with y hy using along_eq V hy

lemma Jet.congr (h : Jet F a) (k : F = G) (l : a = b) : Jet G b := k ▸ l ▸ h

lemma Jet.unique (h : Jet F a) (k : Jet F b) : a = b :=
  funext fun y => (h.rate y).unique (k.rate y)

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
