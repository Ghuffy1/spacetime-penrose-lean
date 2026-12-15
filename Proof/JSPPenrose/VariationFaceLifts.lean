import JSPPenrose.VariationFaceArea
import JSPPenrose.GlobalSurfaceNormalMotion
import JSPPenrose.BoundaryNeumannLift

/-! Independent prescription of the boundary value and inward normal derivative by compact smooth variations. -/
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


open ContinuousLinearMap

def slope (ν : Y.UnitNormalField d) (f : X → ℝ) (p : T) := δ f (Y.map p) (ν.value p)

omit [T2Space T] [T2Space X] [CompactSpace T] in
lemma slope_eq (ν : Y.UnitNormalField d) (f : X → ℝ) :
    slope ν f = normalValue ν (d.gradient f) := by
  funext p
  rw [slope,normalValue,d.gradient_pairing]

omit [T2Space T] [T2Space X] [CompactSpace T] in
lemma slope_regular (ν : Y.UnitNormalField d) (hs : C∞ f) : S∞ (slope ν f) := by
  rw [slope_eq]
  exact normal_regular ν (fun x => d.gradient_smooth (hs x))

omit [T2Space T] in
lemma compact_lift (ν : Y.UnitNormalField d) (e : AsymptoticEnd X)
    {u : T → ℝ} (hu : S∞ u) :
    ∃ f : X → ℝ, C∞ f ∧ HasCompactSupport f ∧ ∀ p, f (Y.map p) = u p := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  obtain ⟨V,hv,hk,he⟩ := Y.exists_compact_smooth_ambient_extension
    (fun p => u p • ν.value p) (ν.speed_value_smooth u hu)
  obtain ⟨W,hw,_,ha⟩ := Y.exists_compact_smooth_ambient_extension ν.value ν.value_smooth
  refine ⟨pair d V W,pair_reg d hv hw,?_,?_⟩
  · apply hk.of_isClosed_subset (isClosed_tsupport _)
    refine closure_mono ?_
    intro x hx hz
    exact hx (by rw [pair,show V x = 0 from hz,map_zero,zero_apply])
  · intro p
    rw [pair,he p,ha p,map_smul,smul_apply,smul_eq_mul,(ν.isUnitNormal p).1,mul_one]

namespace Faces
variable (B : Faces ν)
include B

omit [T2Space T] in
lemma lift_derivative (e : AsymptoticEnd X) {v : T → ℝ} (hv : S∞ v) :
    ∃ f : X → ℝ, C∞ f ∧ HasCompactSupport f ∧ (∀ p, f (Y.map p) = 0) ∧ slope ν f = v := by
  obtain ⟨t,ht,_,_,hz,hn⟩ := d.exists_compact_normalized_boundary_function e
  obtain ⟨u,hu,hc,he⟩ := compact_lift ν e hv
  have hb (p : T) : Y.map p ∈ (𝓡∂ 3).boundary X := B.cover ▸ mem_range_self p
  have hd (p : T) : δ t (Y.map p) (ν.value p) = 1 := by
    change slope ν t p = 1
    rw [slope_eq,← B.normal,boundaryNormalPairing,dite_eq_left (hb p),d.gradient_pairing]
    exact hn ⟨Y.map p,hb p⟩
  refine ⟨u*t,hu.mul ht,hc.mul_right,fun p => ?_,?_⟩
  · rw [Pi.mul_apply,show t (Y.map p) = 0 from hz ⟨_,hb p⟩,mul_zero]
  funext p
  rw [slope,mvfderiv_mul ((hu _).mdifferentiableAt (by simp)) ((ht _).mdifferentiableAt (by simp))]
  simp only [add_apply,smul_apply,smul_eq_mul,show t (Y.map p) = 0 from hz ⟨_,hb p⟩,
    hd p,he p,zero_mul,add_zero,mul_one]

omit [T2Space T] in
lemma lift_jet (e : AsymptoticEnd X) {u v : T → ℝ} (hu : S∞ u) (hv : S∞ v) :
    ∃ f : X → ℝ, C∞ f ∧ HasCompactSupport f ∧ f ∘ Y.map = u ∧ slope ν f = v := by
  obtain ⟨a,ha,hk,he⟩ := compact_lift ν e hu
  obtain ⟨b,hb,hj,hz,hd⟩ := B.lift_derivative e (hv.sub (slope_regular ν ha))
  refine ⟨a+b,ha.add hb,hk.add hj,?_,?_⟩
  · funext p
    rw [Function.comp_apply,Pi.add_apply,he p,hz p,add_zero]
  have ht : slope ν (a+b) = slope ν a + slope ν b := by
    funext p
    rw [slope,mvfderiv_add ((ha _).mdifferentiableAt (by simp))
      ((hb _).mdifferentiableAt (by simp)),add_apply]
    rfl
  rw [ht,hd]
  funext p
  rw [Pi.add_apply,add_sub_cancel]

end Faces
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
