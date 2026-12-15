import JSPPenrose.VariationDyadPair
import JSPPenrose.VariationBoundaryLaw

/-! Selected-cut directions and decay of active constraint derivatives determine the multiplier at infinity. -/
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


open RestCorrection
open scoped RealInnerProductSpace
variable {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}
    {b : Boost} {a₀ : T → ℝ} {Z₀ : SurfaceVectorField T}

structure ChargeDirections (U : Submodule ℝ (Slots d ⊕ T ⊕ I → ℝ)) (t : I)
    (q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d))
    (b : Boost) (w : X → ℝ) : Prop where
  scalar : ∀ (f : X → ℝ) (h : Scalar e f coulomb) (c : ℝ),
    ExactPath e b d q (scalarPath d f h.smooth) c →
    OnCut U (2 * kappa q.mass) t ((8:ℝ) • confSample d w f) 0 0 c ∧ SmallEnd (confSample d w f)
  vector : ∀ (A : Dyads X) (p : SpatialPoint), Dyads.Matches e d A p → ∀ c,
    ExactPath e b d q (fun s D₀ => D₀ = A.family d s) c →
    OnCut U (2 * kappa q.mass) t ((2:ℝ) • dyadSample d w A) 0 0 c ∧ SmallEnd (dyadSample d w A)

omit [TopologicalSpace T] [T2Space T] [CompactSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T] in
theorem ChargeDirections.endVariations (P : ChargeDirections U t q b w)
    (H : Balance N (2 * kappa q.mass) t) (A : Adjoint R) (hw : C∞ w)
    (hz : ZeroLaw N.active w) (J : Interior w N.active R) : EndVariations e R q b := by
  constructor
  · intro f hf c h
    obtain ⟨hd,hs⟩ := P.scalar f hf c h
    obtain ⟨ht,hp⟩ := conf_reg d hf.smooth
    obtain ⟨hi,he⟩ := J.complete e hw A hz ht hp (bdd_scale (by norm_num : (8:ℝ) ≠ 0) hd.bdd) hs
    rw [← conf_pair]
    refine ⟨hi,?_⟩
    rw [← he]
    simpa only [map_smul,smul_eq_mul,confSample] using H.flat hd
  intro Z p hZ c h
  obtain ⟨hd,hs⟩ := P.vector Z p hZ c h
  obtain ⟨hi,he⟩ := J.complete e hw A hz (dyad_time Z d) (dyad_space Z d)
    (bdd_scale (by norm_num : (2:ℝ) ≠ 0) hd.bdd) hs
  rw [← dyad_pair]
  refine ⟨hi,?_⟩
  rw [← he]
  simpa only [map_smul,smul_eq_mul,dyadSample] using H.flat hd

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
