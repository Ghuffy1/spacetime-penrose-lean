import JSPPenrose.VariationExhaustion

/-! Localized multiplier identities as tests of the positive functional on bounded rays. -/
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


def mask (φ : Slots d → ℝ) (f : X → ℝ) : Slots d → ℝ
  | none => 0
  | some y => f y.base * φ (some y)

structure LocalPair (M : Separation.State (Slots d)) (φ : Slots d → ℝ) (g : X → ℝ) : Prop where
  none_zero : φ none = 0
  bdd : Bdd φ
  integrable : Integrable g d.volume
  law : ∀ f, InteriorTest f → Bdd (mask φ f) ∧ M.L (mask φ f) = ∫ x, f x * g x ∂d.volume

theorem Interior.localPair (H : Interior w M R) (ha : C∞ a) (hp : smoothCovector p)
    (hb : Bdd (sample d w a p)) (hi : Integrable (pairing R a p) d.volume) :
    LocalPair M (sample d w a p) (pairing R a p) := by
  refine ⟨rfl,hb,hi,?_⟩
  intro f hf
  have he : mask (sample d w a p) f = test (d := d) w a p f := by
    funext z
    cases z with
    | none => rfl
    | some y => simp only [mask,sample,test,one_mul,mul_div_assoc]
  rw [he]
  exact H.law a p ha hp f hf

namespace LocalPair
variable (h : LocalPair M φ g)
include h

lemma bdd_error (hf : InteriorTest f) : Bdd (φ - mask φ f) := by
  have hn : Bdd (-mask φ f) := by simpa using (h.law f hf).1.smul (-1)
  simpa only [sub_eq_add_neg] using h.bdd.add hn

lemma converges {F : ℕ → X → ℝ} (hf : ∀ n, InteriorTest (F n))
    (hr : ∀ n x, F n x ∈ Icc 0 1) (he : ∀ᵐ x ∂d.volume, ∀ᶠ n in atTop, F n x = 1) :
    Tendsto (fun n => M.L (φ - mask φ (F n))) atTop (𝓝 (M.L φ - ∫ x, g x ∂d.volume)) := by
  have ht := cutoff_integral d hf hr he h.integrable
  apply (tendsto_const_nhds (x := M.L φ) |>.sub ht).congr'
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [map_sub,(h.law _ (hf n)).2]

end LocalPair
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
