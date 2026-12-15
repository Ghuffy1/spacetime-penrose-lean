import JSPPenrose.VariationCompactDirections

/-! Free conformal and pure trace directions give the lapse and shift traces and the normalization of surface gravity. -/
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


open ContinuousLinearMap

def half (N : Multipliers U) (u : T → ℝ) := N.boundary.L u / 2

omit [T2Space T] [T2Space X] [CompactSpace T] in
lemma normal_conformal (R : Potentials d) (ν : Y.UnitNormalField d) (f : X → ℝ) :
    normalValue ν (Normalization.conformal R f) = fun p =>
      (f ∘ Y.map) p * normalValue ν (electric R) p - slope ν f p * R.u (Y.map p) := by
  funext p
  rw [slope_eq,normalValue]
  change d.metric.inner (Y.map p) (f (Y.map p) • electric R (Y.map p) -
    R.u (Y.map p) • d.gradient f (Y.map p)) (ν.value p) = _
  rw [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,map_smul,smul_apply,smul_eq_mul,
    mul_comm (R.u (Y.map p))]
  rfl

namespace CompactDirections
variable (D : CompactDirections U t ν σ m w) (B : Faces ν)
  (H : Balance N (2 * kappa m) t) (A : Adjoint R) (J : FullPair N.active R w)
include D B H A J

lemma conformal_identity (e : AsymptoticEnd X) {u v : T → ℝ} (hu : S∞ u) (hv : S∞ v) :
    half N v = kappa m * (∫ p, u p ∂Y.inducedAreaMeasure d) -
      ∫ p, u p * normalValue ν (electric R) p - v p * R.u (Y.map p) ∂Y.inducedAreaMeasure d := by
  obtain ⟨f,hf,hk,he,hs⟩ := B.lift_jet e hu hv
  have hd := D.conformal f hf hk
  have hh := H.compact hd
  have hc := J.conformal e A hf hk (bdd_scale (by norm_num : (8:ℝ) ≠ 0) hd.bdd)
  rw [B.flux,normal_conformal,he,hs] at hc
  change N.active.L _ + _ * (4 * ∫ p, (f ∘ Y.map) p ∂Y.inducedAreaMeasure d) = _ at hh
  rw [map_smul,smul_eq_mul,hc,he,hs,map_smul,smul_eq_mul] at hh
  rw [half]
  linarith only [hh]

lemma pure_identity (e : AsymptoticEnd X) {u : T → ℝ} (hu : S∞ u) :
    (∫ p, u p * normalValue ν R.Y p ∂Y.inducedAreaMeasure d) =
      half N (fun p => u p * Patch.sign (σ p)) := by
  obtain ⟨f,hf,hk,he⟩ := compact_lift ν e hu
  have hd := D.pure f hf hk
  have hh := H.compact hd
  have hc := J.pure e A hf hk (bdd_scale (by norm_num : (2:ℝ) ≠ 0) hd.bdd)
  have hn : normalValue ν (f • R.Y) = fun p => u p * normalValue ν R.Y p := by
    funext p
    change d.metric.inner (Y.map p) (f (Y.map p) • R.Y (Y.map p)) (ν.value p) = _
    rw [map_smul,smul_apply,smul_eq_mul,he p]
    rfl
  rw [B.flux,hn] at hc
  simp only [map_smul,smul_eq_mul,hc,mul_zero,add_zero,he] at hh
  rw [half,← hh]
  ring

theorem free (e : AsymptoticEnd X) : FreeBoundary R ν σ m (half N) := by
  refine ⟨D.locally,fun _ h => D.pure_identity B H A J e h,?_,?_⟩
  · intro f hf
    have he := D.conformal_identity B H A J e (u := fun _ => 0) contMDiff_const hf
    simpa only [zero_mul,integral_zero,mul_zero,zero_sub,integral_neg,neg_neg] using he
  intro f hf
  have he := D.conformal_identity B H A J e hf (v := 0) contMDiff_const
  simp only [half,map_zero,zero_div,Pi.zero_apply,zero_mul,sub_zero] at he
  rw [integral_mul_const,mul_comm]
  exact (sub_eq_zero.mp he.symm).symm

end CompactDirections
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
