import JSPPenrose.VariationBoundaryLaw
import JSPPenrose.VariationActiveMove
import JSPPenrose.StationaryOutward

/-! A compact spatial variation transports each active constraint up to a tangent change of the testing frame. -/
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

variable {φ ψ : Slots d → ℝ} {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}


open EmbeddedSurface SchwarzschildGraph
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
    [T2Space T] [CompactSpace T]
    {Y : EmbeddedSurface X T} {ν : Y.UnitNormalField d}
    {σ : T → Bool} {m : ℝ} {p₀ : T}
local notation "S∞" => ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞


variable {I : Type*} [TopologicalSpace I] {t : I}
    {U : Submodule ℝ (Slots d ⊕ T ⊕ I → ℝ)} {N : Multipliers U}


structure SpatialMotion (d : SmoothInitialData X) (w : X → ℝ) (Z : SpatialVectorField X)
    (φ : Slots d → ℝ) : Prop where
  end_zero : φ none = 0
  field : Regular Z
  compact : IsCompact (closure {x | Z x ≠ 0})
  transport : ∀ z : Ray d, ∃ (V : SpatialVectorField X) (b : SpatialTangent z.base),
    Regular V ∧ V z.base = z.v ∧ d.metric.inner z.base z.v b = 0 ∧
    φ (some z) = 2 * (moved d V z.base (Z z.base) + d.momentumCovector z.base b) / w z.base

namespace SpatialMotion
variable {Z : SpatialVectorField X} (P : SpatialMotion d w Z φ)
include P

omit [T2Space X] in
lemma active_zero (hd : d.SatisfiesDominantEnergyCondition) (z : Ray d)
    (hi : z.base ∈ (𝓡∂ 3).interior X) : φ (some z) = 0 := by
  obtain ⟨V,b,hv,he,hb,ha⟩ := P.transport z
  have hj := z.contraction hd hv he b
  rw [hb,mul_zero,add_zero] at hj
  rw [ha,z.moved_zero hd hi hv he,hj,add_zero,mul_zero,zero_div]

lemma annihilate (H : Interior w M R) (e : AsymptoticEnd X) (A : Adjoint R)
    (hw : Continuous w) (hz : ZeroLaw M w) (hb : Bdd φ) : M.L φ = 0 :=
  H.edge_null e A hw hz hb P.end_zero (P.active_zero fun x => (A.active x).1)

end SpatialMotion

structure OutwardDirections (U : Submodule ℝ (Slots d ⊕ T ⊕ I → ℝ)) (t : I)
    (ν : Y.UnitNormalField d) (m : ℝ) (w : X → ℝ) (a : T → ℝ) (Z : SurfaceVectorField T) : Prop where
  field : FaceTest.Regular Z
  potential : S∞ a
  motion : ∀ u : T → ℝ, S∞ u → (∀ p, 0 ≤ u p) →
    ∃ (V : SpatialVectorField X) (φ : Slots d → ℝ) (s : ℝ),
      (∀ p, V (Y.map p) = u p • ν.value p) ∧ SpatialMotion d w V φ ∧
      0 ≤ s ∧ OnCut U (2 * kappa m) t φ (Y.surfaceDriftOperator d a Z u) s 0

variable {a₀ : T → ℝ} {Z₀ : SurfaceVectorField T}

omit [T2Space T] [CompactSpace T] in
theorem OutwardDirections.outward (O : OutwardDirections U t ν m w a₀ Z₀)
    (H : Balance N (2 * kappa m) t) (e : AsymptoticEnd X) (A : Adjoint R)
    (hw : Continuous w) (hz : ZeroLaw N.active w) (J : Interior w N.active R)
    (hm : 0 < m) : Outward Y d (half N) a₀ Z₀ := by
  refine ⟨O.field,O.potential,?_⟩
  intro u hu hn
  obtain ⟨V,φ,s,_,P,hs,D⟩ := O.motion u hu hn
  have he := H.compact D
  rw [P.annihilate J e A hw hz D.bdd,zero_add] at he
  rw [half,← he,kappa]
  positivity

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
