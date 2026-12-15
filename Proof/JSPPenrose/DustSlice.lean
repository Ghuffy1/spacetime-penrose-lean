import JSPPenrose.DustCompact

/-! Normal slice tests from the intrinsic first variation for arbitrary compact interior tensor perturbations. -/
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

open Parallel
variable {A P : Operator X} {Z : SpatialVectorField X} {a b : Slots d → ℝ}
    {area : Operator X → I → ℝ}


def Matches (d : SmoothInitialData X) (w : X → ℝ) (A P : Operator X)
    (Z : SpatialVectorField X) (a : Slots d → ℝ) : Prop :=
  a none = 0 ∧ ∀ z : Ray d, ∀ n : ℕ, ∀ B : Fin n → SpatialVectorField X,
    Frame d z.base B → ∀ V, Flat d z.base V → V z.base = z.v →
      a (some z) = response d A P Z B z.base V / w z.base

lemma Matches.unique (h : Matches d w A P Z a) (k : Matches d w A P Z b) : a = b := by
  funext s
  cases s with
  | none => exact h.1.trans k.1.symm
  | some z =>
    let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    obtain ⟨B,H,_⟩ := Parallel.frame d z.base (stdOrthonormalBasis ℝ (SpatialTangent z.base))
    obtain ⟨V,r,hv⟩ := Parallel.extend d z.v
    exact (h.2 z _ B H V r hv).trans (k.2 z _ B H V r hv).symm

def InteriorDirections (U : Submodule ℝ (Slots d ⊕ T ⊕ I → ℝ)) (c : ℝ)
    (w : X → ℝ) (area : Operator X → I → ℝ) : Prop :=
  ∀ (A P : Operator X) (Z : SpatialVectorField X), CompactTest d A P Z →
    Continuous (area A) ∧ ∃ a, Matches d w A P Z a ∧ Direction U c a 0 (area A) 0

lemma InteriorDirections.direction (H : InteriorDirections U c w area)
    (k : CompactTest d A P Z) (r : Matches d w A P Z a) :
    Continuous (area A) ∧ Direction U c a 0 (area A) 0 := by
  obtain ⟨h,b,hb,hs⟩ := H _ _ _ k
  exact ⟨h,r.unique hb ▸ hs⟩

include hd
lemma test_matches (w : X → ℝ) (hf : InteriorTest f) (he : 0 < ε) :
    Matches d w (halfMetric d f) (deformation d f ε) (flux d f) (testSlot d w f ε) := by
  refine ⟨rfl,?_⟩
  intro z n B h V k hv
  rw [testSlot,response_eq hd he hf.1 z h k hv]

theorem slice (G : Separation.Area F) (hw : Continuous w) (hw' : ∀ x, 0 < w x)
    (H : InteriorDirections U c w area)
    (h : ∀ f, InteriorTest f → area (halfMetric d f) = G.normal f) :
    G.SliceTests U c := by
  apply tests hd G hw hw'
  intro f hf
  rw [← h f hf]
  have hs := fun t ht => H.direction (compact_normal hd hf ht) (test_matches hd w hf (ε:=t) ht)
  exact ⟨(hs 1 one_pos).1,fun t ht => (hs t ht).2⟩

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
