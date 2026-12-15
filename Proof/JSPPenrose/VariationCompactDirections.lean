import JSPPenrose.VariationOnCut
import JSPPenrose.VariationPureTrace
import JSPPenrose.VariationFaceLifts

/-! Admissible compact directions on a selected cut and their consequences for the active moments. -/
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


structure CompactDirections (U : Submodule ℝ (Slots d ⊕ T ⊕ I → ℝ)) (t : I)
    (ν : Y.UnitNormalField d) (σ : T → Bool) (m : ℝ) (w : X → ℝ) : Prop where
  locally : ∀ p, ∀ᶠ q in 𝓝 p, σ q = σ p
  conformal : ∀ f : X → ℝ, C∞ f → HasCompactSupport f →
    OnCut U (2 * kappa m) t ((8:ℝ) • confSample d w f) ((4:ℝ) • slope ν f)
      (4 * ∫ p, f (Y.map p) ∂Y.inducedAreaMeasure d) 0
  pure : ∀ f : X → ℝ, C∞ f → HasCompactSupport f →
    OnCut U (2 * kappa m) t ((2:ℝ) • pureSample d w f)
      (fun p => f (Y.map p) * Patch.sign (σ p)) 0 0
  stress : ∀ f : X → ℝ, InteriorTest f → ∀ V W : SpatialVectorField X, Regular V → Regular W →
    OnCut U (2 * kappa m) t ((2:ℝ) • sample d w (stressTime d f V W) (stressSpace d f V W)) 0 0 0
  metric : ∀ f : X → ℝ, InteriorTest f → ∀ V W : SpatialVectorField X, Regular V → Regular W →
    OnCut U (2 * kappa m) t (sample d w (MetricTest.time d f V W) (MetricTest.space d f V W)) 0 0 0

namespace CompactDirections
variable (D : CompactDirections U t ν σ m w) (B : Faces ν)
  (H : Balance N (2 * kappa m) t)
include D B H

omit [T2Space X] [CompactSpace T] in
lemma zeroLaw : ZeroLaw N.active w := by
  intro f hf
  have hz (p : T) := hf.boundary (Y.map p) (B.cover ▸ mem_range_self p)
  have ht : slope ν f = 0 := by
    funext p
    rw [slope_eq,normalValue,(hz p).2,map_zero,zero_apply,Pi.zero_apply]
  have hg : (fun p => f (Y.map p)) = (fun _ => 0) := funext fun p => (hz p).1
  have hd := D.conformal f hf.smooth hf.compact
  rw [ht,smul_zero,hg,integral_zero,mul_zero] at hd
  exact ⟨bdd_scale (by norm_num : (8:ℝ) ≠ 0) hd.bdd,H.kill (by norm_num) hd⟩

omit [T2Space X] [CompactSpace T] in
lemma tests : LocalTests N.active w := by
  constructor
  · intro f hf
    have hb (x : X) (hx : x ∈ (𝓡∂ 3).boundary X) :
        f x = 0 ∧ d.gradient f x = 0 := by
      have hn : x ∉ tsupport f := by
        rw [← (𝓡∂ 3).compl_interior] at hx
        exact fun h => hx (hf.2.2 h)
      exact ⟨(test_vanishes (d := d) hn).1,(test_vanishes (d := d) hn).2.1⟩
    exact (D.zeroLaw B H f ⟨hf.1,hf.2.1,hb⟩).2
  · exact fun f hf V W hv hw => H.kill (by norm_num) (D.stress f hf V W hv hw)
  · intro f hf V W hv hw
    simpa only [mul_zero] using H.flat (D.metric f hf V W hv hw)

omit [CompactSpace T] in
theorem adjoint (e : AsymptoticEnd X) (hw : Continuous w) (hd : d.SatisfiesDominantEnergyCondition)
    (J : Interior w N.active R) : Adjoint R ∧ FullPair N.active R w := by
  have A := J.adjoint e hd (D.tests B H)
  exact ⟨A,J.fullPair e A hw (D.zeroLaw B H)⟩

end CompactDirections
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
