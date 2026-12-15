import JSPPenrose.NormalizeVariation

/-! The Schwarzschild realization for the actual timelike ADM vector, conditional on the variational identities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

open EmbeddedSurface
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
  {Y : EmbeddedSurface X T} {p : T}
  {n : ∀ p, SpatialTangent (Y.map p)} {σ : T → Bool} {m : ℝ}
  {f : X → ℝ}

open SchwarzschildGraph

variable {ν : Y.UnitNormalField d} {a : T → ℝ} {Z : SurfaceVectorField T}
    {η : (T → ℝ) → ℝ}


variable [T2Space X] [T2Space T] [CompactSpace T]

attribute [local instance] boundaryRealizationMeasurable boundaryRealizationBorel
attribute [local instance] originalMeasurable originalBorel
open RestCorrection Normalization
open scoped RealInnerProductSpace
variable [ConnectedSpace X] [NoncompactSpace X] [Nonempty T]
  {e : AsymptoticEnd X} {t : ℝ} {v : SpatialPoint}
  {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

def restFrame (q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d))
    (hq : ‖q.momentum‖ < q.energy) : Boost :=
  (Boost.of_timelike q.energy q.momentum hq).choose

omit [ConnectedSpace X] [NoncompactSpace X] [T2Space X] in
lemma frame_coordinates (hq : ‖q.momentum‖ < q.energy) :
    (restFrame q hq).m = q.mass ∧
    (restFrame q hq).γ = q.energy / q.mass ∧
    (restFrame q hq).p = q.mass⁻¹ • q.momentum := by
  let b := restFrame q hq
  obtain ⟨he,ht,hp⟩ := (Boost.of_timelike q.energy q.momentum hq).choose_spec
  change b.m = q.mass at he
  change b.m * b.γ = q.energy at ht
  change b.m • b.p = q.momentum at hp
  refine ⟨he,?_,?_⟩
  · change b.γ = _
    rw [← he,← ht,mul_div_cancel_left₀ _ b.positive.ne']
  change b.p = _
  rw [← he,← hp,inv_smul_smul₀ b.positive.ne']

theorem charged_rigidity (hq : ‖q.momentum‖ < q.energy)
    (hd : e.HasRequiredDecay d) (H : Adjoint R)
    (B : FreeBoundary R ν σ q.mass η) (O : Outward Y d η a Z)
    (cover : Set.range Y.map = (𝓡∂ 3).boundary X)
    (P : EndVariations e R q (restFrame q hq))
    (area : d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X) = 16 * Real.pi * q.mass^2) :
    ∃ F, Patch.Realizes d q.mass F := by
  have hm : 0 < q.mass := by
    rw [← (frame_coordinates hq).1]
    exact (restFrame q hq).positive
  exact normalized_rigidity H B O cover hm hd (P.pairings hd) area

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
