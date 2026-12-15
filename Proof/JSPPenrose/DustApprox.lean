import JSPPenrose.DustChange
import JSPPenrose.VariationFreeTrace

/-! Normal test approximation by smooth matter responses, without a lower bound on the energy density. -/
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

namespace Dust
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000
open ContinuousLinearMap
variable {ε : ℝ} {u v : SpatialTangent x}
local notation "μ" => d.intrinsicEnergyDensity
local notation "J" => d.momentumCovector

variable (hd : d.SatisfiesDominantEnergyCondition)
local notation "j" => current d
local notation "K" => d.secondFundamentalForm
local notation "N" => d.intrinsicTensorNormSq d.secondFundamentalForm
local notation "L" => d.tangentNorm

variable {T I : Type*} [TopologicalSpace I]
  {U : Submodule ℝ (Slots d ⊕ T ⊕ I → ℝ)} {c : ℝ} {F : Separation.TraceFamily X I}

def testSlot (d : SmoothInitialData X) (w f : X → ℝ) (ε : ℝ) : Slots d → ℝ
  | none => 0
  | some z => 2 * linear d f ε z / w z.base

include hd

lemma slot_eq (hf : InteriorTest f) (w : X → ℝ) (he : 0 < ε) :
    testSlot d w f ε = errorSlot d w f ε := by
  funext s
  cases s with
  | none => rfl
  | some z =>
    by_cases hz : z.base ∈ tsupport f
    · rw [testSlot,errorSlot,cancel hd he z (hf.2.2 hz)]
      ring
    obtain ⟨h0,hg,_⟩ := test_vanishes (d := d) hz
    have ht : δ f z.base = 0 := (d.gradient_eq_zero_iff f _).mp hg
    simp [testSlot,errorSlot,linear,time,space,h0,hg,ht,remainder_zero z hz]

theorem small (hf : InteriorTest f) (hw : Continuous w) (hw' : ∀ x, 0 < w x)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s, |testSlot d w f ε s| ≤ a := by
  filter_upwards [error_uniform hd hf hw hw' ha,self_mem_nhdsWithin] with t ht he
  rw [slot_eq hd hf w he]
  exact ht

def Directions (B : Separation.Area F) (U : Submodule ℝ (Slots d ⊕ T ⊕ I → ℝ))
    (w : X → ℝ) (c : ℝ) : Prop :=
  ∀ f : X → ℝ, InteriorTest f → Continuous (B.normal f) ∧
    ∀ ε, 0 < ε → Direction U c (testSlot d w f ε) 0 (B.normal f) 0

theorem tests (B : Separation.Area F) (hw : Continuous w) (hw' : ∀ x, 0 < w x)
    (H : Directions B U w c) : B.SliceTests U c := by
  intro f hf
  obtain ⟨h1,h2⟩ := H f hf
  refine ⟨h1,?_⟩
  intro a ha
  obtain ⟨t,ht,he⟩ := ((small hd hf hw hw' ha).and
    self_mem_nhdsWithin).exists
  exact ⟨_,_,h2 t he,ht,fun y => by simpa using ha.le⟩

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
