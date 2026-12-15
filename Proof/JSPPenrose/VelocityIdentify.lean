import JSPPenrose.VelocityTrace

/-! Identifying a velocity by fixing the base point after obtaining the moving-point estimate. -/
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

local notation "J" => SpatialIndex
local notation "𝑔" => d.metric.inner
variable {o : X} {P : Local.Window o} {D : ℝ → SmoothInitialData X} {A : Operator X}
  {Y Z : ℝ → SpatialVectorField X} {U : SpatialVectorField X}

omit [T2Space X]

lemma Jet.identify (h : Jet F a) (k : Jet G b) (he : ∀ t, F t x = G t x) :
    a x = b x := by
  have h₁ := (h.rate x).precomp (j := fun _ : X => x) (x:=x) continuousAt_const
  have h₂ := (k.rate x).precomp (j := fun _ : X => x) (x:=x) continuousAt_const
  have hfg : (fun t (_ : X) => F t x) = (fun t _ => G t x) :=
    funext fun t => funext fun _ => he t
  rw [hfg] at h₁
  exact h₁.unique h₂

lemma Jet.convert (h : Jet F a)
    (k : ∀ x, ∃ (G : ℝ → X → ℝ) (b : X → ℝ), Jet G b ∧
      (∀ t, F t x = G t x) ∧ b x = c x) : Jet F c := by
  apply h.congr rfl
  funext x
  obtain ⟨G,b,hg,he,hb⟩ := k x
  exact (h.identify hg he).trans hb

lemma Jet.value (h : Jet F a) (he : ∀ t, F t x = 0) : a x = 0 :=
  h.identify (Jet.const 0) he

lemma Jet.same (h : Jet F a) (k : Jet G b) (he : ∀ t y, F t y = G t y) :
    a = b := funext fun x => h.identify k fun t => he t x

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
