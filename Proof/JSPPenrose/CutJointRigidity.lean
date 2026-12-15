import JSPPenrose.AreaRigidity
import JSPPenrose.CutEnvelope
import JSPPenrose.CutVolume

/-! Maximal selection and equality on the constructed compact family of least-area cut limits. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

variable {φ ψ : Slots d → ℝ} {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}


open EmbeddedSurface SchwarzschildGraph
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
    [T2Space T] [CompactSpace T]
    {Y : EmbeddedSurface X T} {ν : Y.UnitNormalField d}
    {σ : T → Bool} {m : ℝ} {p₀ : T}
local notation "S∞" => ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞


variable {I : Type*} [TopologicalSpace I] {t : I}
    {U : Submodule ℝ (Slots d ⊕ T ⊕ I → ℝ)} {N : Multipliers U}


open RestCorrection
open scoped RealInnerProductSpace
variable {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}
    {b : Boost} {a₀ : T → ℝ} {Z₀ : SurfaceVectorField T}

open Separation.Area
variable {X₀ I₀ : Type*} [TopologicalSpace X₀]
  [ChartedSpace (EuclideanHalfSpace 3) X₀] [IsManifold (𝓡∂ 3) ∞ X₀]
  [TopologicalSpace I₀] [CompactSpace I]
  {F₀ : Separation.TraceFamily X₀ I₀} {F : Separation.TraceFamily X I} {V₀ : I₀ → ℝ} {t₀ : I₀}
variable [ConnectedSpace X] [NoncompactSpace X]

variable {Y₁ : T → BoundaryPoint X} {σ₁ : ConnectedComponents (BoundaryPoint X) → HorizonSign}

open Parallel Velocity.Mixed

open Cuts
variable {W₁ : CompactExhaustion X}
    {F₁ : Separation.TraceFamily X (joint d e W₁)} {t₁ : joint d e W₁}

def JointIndex (hb : ((𝓡∂ 3).boundary X).Nonempty) (t : joint d e W₁) : family d W₁ :=
  ⟨t.val.1,Joint.limits_record t hb⟩

def jointScore (hb : ((𝓡∂ 3).boundary X).Nonempty) (t : joint d e W₁) : ℝ :=
  Cuts.Index.score (JointIndex hb t)

omit [NoncompactSpace X] in
theorem score_cont (hb : ((𝓡∂ 3).boundary X).Nonempty) :
    Continuous (jointScore (d:=d) (e:=e) (W₁:=W₁) hb) :=
  (Cuts.Index.score_continuous d W₁).comp
    ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun t => Joint.limits_record t hb))


theorem maximal_joint (hq : ‖q.momentum‖ < q.energy)
    (hd : e.HasRequiredDecay d) (hc : d.IsComplete) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition)
    (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (hθ : ∀ p : BoundaryPoint X,
      d.boundaryUnitNormal.nullExpansion (σ₁ (ConnectedComponents.mk p)) p = 0)
    (he : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass ^ 2)
    (G : Separation.Area F₁)
    (hn : ∀ f : X → ℝ, InteriorTest f → (Joint.action d e W₁) (Dust.halfMetric d f) = G.normal f)
    (hr : HalfInequality.{u}) :
    ∃ t₁, FreeZero F₁ t₁ ∧ ∀ y, FreeZero F₁ y → jointScore hb y ≤ jointScore hb t₁ := by
  let : CompactSpace (joint d e W₁) := isCompact_iff_compactSpace.mp (Joint.compact d e W₁ hb)
  let : Nonempty (joint d e W₁) := Joint.nonempty W₁ hd hb
  exact maximal_from_half hq hd hc hi hdec hb hθ he (score_cont hb) G (Joint.action d e W₁) (Joint.regular d e W₁) hn
    (fun P u _ => Joint.envelope W₁ hd hb P u) hr

theorem joint_rigidity (hq : ‖q.momentum‖ < q.energy)
    (hd : e.HasRequiredDecay d) (hc : d.IsComplete) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition)
    (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (hθ : ∀ p : BoundaryPoint X,
      d.boundaryUnitNormal.nullExpansion (σ₁ (ConnectedComponents.mk p)) p = 0)
    (hH : ∀ p, 0 ≤ d.boundaryUnitNormal.meanCurvature p)
    (area : d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X) = 16 * Real.pi * q.mass ^ 2)
    (he : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass ^ 2)
    (E : Included F₀ F₁ V₀ t₀ t₁) (ht : FreeZero F₀ t₀)
    (hmax : ∀ s, FreeZero F₀ s → V₀ s ≤ V₀ t₀)
    (G : Separation.Area F₁)
    (hZ : ZeroOnSeam t₁ (Joint.action d e W₁)) (hT : AtSeam d t₁ (Joint.action d e W₁))
    (hn : ∀ f : X → ℝ, InteriorTest f → (Joint.action d e W₁) (Dust.halfMetric d f) = G.normal f)
    (hr : HalfInequality.{u}) :
    ∃ Φ, Patch.Realizes d q.mass Φ := by
  let : CompactSpace (joint d e W₁) := isCompact_iff_compactSpace.mp (Joint.compact d e W₁ hb)
  let : Nonempty (joint d e W₁) := ⟨t₁⟩
  exact mixed_from_half hq hd hc hi hdec hb hθ hH area he E ht hmax G (Joint.action d e W₁) (Joint.regular d e W₁) hZ hT hn
    (fun P u _ => Joint.envelope W₁ hd hb P u) hr

end Robinson.Moments


end JSPPenrose.FixedProfileJet.ExhaustionData
