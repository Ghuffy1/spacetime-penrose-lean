import JSPPenrose.SheetStripTransfer

/-! The portion of a strip over an open set of labels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    {p : M} {x : ℝ × S}
local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)

variable {U F V K O U' V' F' : Set M} {C κ d : ℝ}
    {altered : SmoothInitialData M} {r : ℝ} {e : OpenPartialHomeomorph M (ℝ × S)}

variable (L : SheetStrip data altered U F V C κ S)

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace SurfacePoint Y]
    [TopologicalSpace X] [ChartedSpace SurfacePoint X]

structure StripPiece (data altered : SmoothInitialData M) (U F V : Set M)
    (C κ : ℝ) (S : Type*) [TopologicalSpace S] [ChartedSpace SurfacePoint S] (D : Set S) where
  e : OpenPartialHomeomorph M (ℝ × S)
  d : ℝ
  γ : S → SurfacePoint → ℝ
  positive : 0 < d
  target : ∀ x ∈ e.target, x.2 ∈ D
  box : Icc (-1-d) d ×ˢ D ⊆ e.target
  location : e.source ⊆ V
  inside : e.source ⊆ (𝓡∂ 3).interior M
  forward : ContMDiffOn (𝓡∂ 3) 𝓟₃ ∞ e e.source
  backward : ContMDiffOn 𝓟₃ (𝓡∂ 3) ∞ e.symm e.target
  region : ∀ p ∈ e.source, p ∈ U ↔ -1 < (e p).1
  trapped : ∀ p ∈ e.source, p ∈ F ↔ (e p).1 ≤ 0
  cover : U ∩ F ⊆ e.source
  agreement : ∀ p ∈ e.source, (e p).1 = -1 → ∀ᶠ q in 𝓝 p, FlipAgreement altered (stripTurn e) q
  attached : ∀ x : ℝ × S, x.2 ∈ D → x.1 ∈ Icc (-1:ℝ) 0 → ∀ v : ℝ × SurfacePoint,
    γ x.2 v.2 ≤ C ^ 2 * stripNorm altered e.symm x v ^ 2
  original : ∀ x : ℝ × S, x.2 ∈ D → x.1 ∈ Ioc (0:ℝ) d → ∀ v : ℝ × SurfacePoint,
    stripNorm data e.symm x v ^ 2 ≤ κ^2 * v.1^2 + γ x.2 v.2 ∧
    κ^2 * v.1^2 + γ x.2 v.2 ≤ C ^ 2 * stripNorm altered e.symm x v ^ 2

namespace StripPiece
variable {D : Set S} (P : StripPiece data altered U F V C κ S D)

theorem attached_box (hd : x.2 ∈ D) (hx : x.1 ∈ Icc (-1:ℝ) 0) : x ∈ P.e.target :=
  P.box ⟨⟨(sub_le_self _ P.positive.le).trans hx.1,hx.2.trans P.positive.le⟩,hd⟩

theorem outer_box (hd : x.2 ∈ D) (hx : x.1 ∈ Ioc (0:ℝ) P.d) : x ∈ P.e.target :=
  P.box ⟨⟨by linarith only [hx.1,P.positive],hx.2⟩,hd⟩

end StripPiece

end JSPPenrose.FixedProfileJet.ExhaustionData
