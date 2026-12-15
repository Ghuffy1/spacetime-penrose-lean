import JSPPenrose.VariationRemove
import JSPPenrose.VariationFaceGreen

/-! From interior first moments to global integrals for all tested directions of sufficiently fast decay. -/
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


def ZeroLaw (M : Separation.State (Slots d)) (w : X → ℝ) : Prop :=
  ∀ f, ZeroJet d f → Bdd (confSample d w f) ∧ M.L (confSample d w f) = 0

structure FullPair (M : Separation.State (Slots d)) (R : Potentials d) (w : X → ℝ) : Prop where
  law : ∀ (a : X → ℝ) (p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ),
    C∞ a → smoothCovector p → Bdd (sample d w a p) → SmallEnd (sample d w a p) →
    Integrable (pairing R a p) d.volume → M.L (sample d w a p) = ∫ x, pairing R a p x ∂d.volume

theorem Interior.fullPair (H : Interior w M R) (e : AsymptoticEnd X) (A : Adjoint R)
    (hw : Continuous w) (hz : ZeroLaw M w) : FullPair M R w := by
  obtain ⟨u,hu,hl⟩ := square_exists d e
  obtain ⟨hb,he⟩ := hz u hu
  obtain ⟨hc,hp⟩ := conf_reg d hu.smooth
  have hi := (conformal_flux A e hu.smooth hu.compact).1
  have hm := H.localPair hc hp hb hi
  constructor
  intro a p ht hq hd hs hj
  exact (H.localPair ht hq hd hj).remove e hs hm (he.trans (hu.integral A e).symm)
    hu H.weight hw hl

theorem FullPair.conformal (J : FullPair M R w) (e : AsymptoticEnd X) (A : Adjoint R)
    (hs : C∞ f) (hk : HasCompactSupport f) (hb : Bdd (confSample d w f)) :
    M.L (confSample d w f) =
      -(∫ x in (𝓡∂ 3).boundary X,
        d.boundaryNormalPairing (Normalization.conformal R f) x ∂d.surfaceAreaMeasure) := by
  obtain ⟨hc,hp⟩ := conf_reg d hs
  obtain ⟨hi,he⟩ := conformal_flux A e hs hk
  have hx : SmallEnd (confSample d w f) :=
    smallEnd_of_compact hk (confSample_zero d w)
  exact (J.law _ _ hc hp hb hx hi).trans he

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
