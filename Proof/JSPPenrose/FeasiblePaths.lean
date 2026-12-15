import JSPPenrose.FeasibleBoundary
import JSPPenrose.FeasibleEnvelope

/-! No positive direction from pathwise constraint and area variations at equality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] {d : SmoothInitialData X} {e : AsymptoticEnd X}

namespace Robinson.Moments.Feasible
open Normalization Twist
variable {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)} {b : Boost}

open SchwarzschildGraph Separation
variable [T2Space X] [ConnectedSpace X]
  {T : Type*} [TopologicalSpace T] [CompactSpace T] {I : Type*}
  {U : Submodule ℝ (Slots d ⊕ T ⊕ I → ℝ)} {D : ℝ → SmoothInitialData X}
  {a : Slots d → ℝ} {θ : T → ℝ} {w : X → ℝ} {h : I → ℝ} {l : ℝ}
  {Y : T → BoundaryPoint X} {σ : ConnectedComponents (BoundaryPoint X) → HorizonSign}

structure Path (q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d))
    (b : Boost) (w : X → ℝ) (Y : T → BoundaryPoint X)
    (σ : ConnectedComponents (BoundaryPoint X) → HorizonSign) (D : ℝ → SmoothInitialData X)
    (a : Slots d → ℝ) (θ : T → ℝ) (h : I → ℝ) (l : ℝ) : Prop where
  constraint : ConstraintChange D w a
  exterior : TailStrict D a
  expansion : FaceChange D Y σ θ
  area : Envelope (fun s => (D s).minimumSmoothEnclosingArea) h
  admissible : ∀ᶠ s in 𝓝[>] (0:ℝ), (D s).IsComplete ∧ e.HasRequiredDecay (D s) ∧
    (D s).HasIntegrableConstraints ∧
    ∃ q' : ADMCharges (e.metricInCoordinates (D s)) (e.tensorInCoordinates (D s)),
      ‖q'.momentum‖ < q'.energy ∧ supportEnergy b q' = supportEnergy b q + s*l

def Paths (q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d))
    (b : Boost) (w : X → ℝ) (Y : T → BoundaryPoint X)
    (σ : ConnectedComponents (BoundaryPoint X) → HorizonSign)
    (U : Submodule ℝ (Slots d ⊕ T ⊕ I → ℝ)) : Prop :=
  ∀ f ∈ U, ∃ D a θ h l, Path q b w Y σ D a θ h l ∧
    f = join a (join θ (fun i => 2 * kappa q.mass * h i - 16 * Real.pi * l))

theorem Paths.forbidden (hq : ‖q.momentum‖ < q.energy)
    (H : Paths q (restFrame q hq) w Y σ U)
    (he : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass^2)
    (hw : ∀ x, 0 < w x) (hd : d.SatisfiesDominantEnergyCondition)
    (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (ham : ∀ A : SmoothInitialData X, SmoothWindow.HasOutermost A)
    (hr : HalfInequality.{u}) : Forbidden U := by
  intro f hf
  obtain ⟨D,a,θ,h,l,P,rfl⟩ := H f hf
  rintro ⟨ε,hε,hp⟩
  have ha : Positive a := ⟨ε,hε,fun z => hp (.inl z)⟩
  have hθ : Positive θ := ⟨ε,hε,fun z => hp (.inr (.inl z))⟩
  have hm : 0 < q.mass := by
    rw [← (frame_coordinates hq).1]
    exact (restFrame q hq).positive
  have he' : (D 0).minimumSmoothEnclosingArea = 16 * Real.pi * q.mass^2 := by
    rw [P.constraint.initial,he]
  apply no_positive hm he' P.area _ ⟨ε,hε,fun z => hp (.inr (.inr z))⟩
  filter_upwards [P.constraint.global P.exterior hw ha hd,P.expansion.trapped hθ,P.admissible]
    with s h1 h2 h3
  obtain ⟨hc,hd',hi,q',ht,heq⟩ := h3
  have hh : StrictTimelike (D s) e q' := ⟨hb,hc,hd',hi,h1,⟨σ,h2⟩,ht⟩
  simpa only [heq,support_eq hq] using support_bound (restFrame q hq) hh ham hr

end Robinson.Moments.Feasible

end JSPPenrose.FixedProfileJet.ExhaustionData
