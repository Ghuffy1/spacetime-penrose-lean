import JSPPenrose.VariationNormalSquare
import JSPPenrose.VariationResidual

/-! Uniform control near the boundary for the squared defining function. -/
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


def confSample (d : SmoothInitialData X) (w f : X → ℝ) :=
  sample d w (confTime d f) (confSpace d f)

omit [T2Space X] in
lemma confSample_zero (d : SmoothInitialData X) (w : X → ℝ) (z : Ray d)
    (hx : z.base ∉ tsupport f) : confSample d w f (some z) = 0 := by
  obtain ⟨_,hg,hl⟩ := test_vanishes (d := d) hx
  simp [confSample,sample,test,confTime,confSpace,hg,hl]

omit [T2Space X] in
lemma confSample_estimate (d : SmoothInitialData X) (hw : ∀ x, 0 < w x)
    (f : X → ℝ) (z : Ray d) :
    confSample d w f (some z) * w z.base ≤
      -d.laplacian f z.base + (pair d (raised d (d.gradient f)) (raised d (d.gradient f)) z.base + 1) / 2 := by
  have ht := ray_upper z (raised d (d.gradient f))
  simp only [Twist.raised,shape_pair] at ht
  simp only [confSample,sample,test,confTime,confSpace,one_mul,div_mul_cancel₀ _ (hw _).ne']
  exact add_le_add le_rfl ht

omit [T2Space X] in
lemma ZeroJet.near_boundary (hf : ZeroJet d f) (hw : ∀ x, 0 < w x) (hc : Continuous w)
    (hl : ∀ x ∈ (𝓡∂ 3).boundary X, 2 ≤ d.laplacian f x) :
    ∃ D : Set X, IsOpen D ∧ (𝓡∂ 3).boundary X ⊆ D ∧
      ∃ W : ℝ, ∀ z : Ray d, z.base ∈ D → W * confSample d w f (some z) ≤ -1 := by
  let Z := raised d (d.gradient f)
  let a := fun x => -d.laplacian f x + (pair d Z Z x + 1) / 2
  have hz : Regular Z := raised_regular d (fun x => d.gradient_smooth (hf.smooth x))
  have ha : C∞ a := fun x => (d.laplacian_smoothAt (hf.smooth x)).neg.add
    (((pair_reg d hz hz x).add contMDiffAt_const).div_const 2)
  obtain ⟨W,hW⟩ := (hf.compact.image hc).isBounded.exists_norm_le
  refine ⟨{x | a x < -1},isOpen_lt ha.continuous continuous_const,?_,W,?_⟩
  · intro x hx
    have he : Z x = 0 := by rw [show Z x = shape d x (d.gradient f x) from rfl,(hf.boundary x hx).2,map_zero]
    change -d.laplacian f x + (pair d Z Z x + 1) / 2 < -1
    simp only [pair,he,map_zero]
    linarith only [hl x hx]
  intro z h
  have hn : confSample d w f (some z) * w z.base < -1 := (confSample_estimate d hw f z).trans_lt h
  have ht : confSample d w f (some z) < 0 := by
    by_contra! h₀
    linarith only [hn,mul_nonneg h₀ (hw z.base).le]
  have hs : z.base ∈ tsupport f := of_not_not fun h' => ht.ne (confSample_zero d w z h')
  have hm : w z.base ≤ W := (le_abs_self _).trans (hW _ ⟨_,hs,rfl⟩)
  rw [mul_comm]
  exact (mul_le_mul_of_nonpos_left hm ht.le).trans hn.le

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
