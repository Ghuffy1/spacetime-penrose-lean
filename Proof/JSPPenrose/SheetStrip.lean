import JSPPenrose.TaperedTurnAgreement
import JSPPenrose.TaperedLengthBounds

/-! A collar on an open sheet with full control up to its terminal level. -/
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
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
    {p : M} {x : ℝ × S}
local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)

variable {U F V K O U' V' F' : Set M} {C κ d : ℝ}
    {altered : SmoothInitialData M} {r : ℝ} {e : OpenPartialHomeomorph M (ℝ × S)}

structure SheetStrip (data altered : SmoothInitialData M) (U F V : Set M)
    (C κ : ℝ) (S : Type*) [TopologicalSpace S] [ChartedSpace SurfacePoint S] where
  e : OpenPartialHomeomorph M (ℝ × S)
  d : ℝ
  γ : S → SurfacePoint → ℝ
  positive : 0 < d
  box : Icc (-1-d) d ×ˢ (univ : Set S) ⊆ e.target
  location : e.source ⊆ V
  inside : e.source ⊆ (𝓡∂ 3).interior M
  forward : ContMDiffOn (𝓡∂ 3) 𝓟₃ ∞ e e.source
  backward : ContMDiffOn 𝓟₃ (𝓡∂ 3) ∞ e.symm e.target
  region : ∀ p ∈ e.source, p ∈ U ↔ -1 < (e p).1
  trapped : ∀ p ∈ e.source, p ∈ F ↔ (e p).1 ≤ 0
  cover : U ∩ F ⊆ e.source
  agreement : ∀ p ∈ e.source, (e p).1 = -1 → ∀ᶠ q in 𝓝 p, FlipAgreement altered (stripTurn e) q
  attached : ∀ x : ℝ × S, x.1 ∈ Icc (-1:ℝ) 0 → ∀ v : ℝ × SurfacePoint,
    γ x.2 v.2 ≤ C ^ 2 * stripNorm altered e.symm x v ^ 2
  original : ∀ x : ℝ × S, x.1 ∈ Ioc (0:ℝ) d → ∀ v : ℝ × SurfacePoint,
    stripNorm data e.symm x v ^ 2 ≤ κ^2 * v.1^2 + γ x.2 v.2 ∧
    κ^2 * v.1^2 + γ x.2 v.2 ≤ C ^ 2 * stripNorm altered e.symm x v ^ 2

variable (L : SheetStrip data altered U F V C κ S)

namespace SheetStrip
omit [IsManifold (𝓡 2) ∞ S]

theorem attached_box (hx : x.1 ∈ Icc (-1:ℝ) 0) : x ∈ L.e.target :=
  L.box ⟨⟨(sub_le_self _ L.positive.le).trans hx.1,hx.2.trans L.positive.le⟩,mem_univ _⟩

theorem outer_box (hx : x.1 ∈ Ioc (0:ℝ) L.d) : x ∈ L.e.target :=
  L.box ⟨⟨by linarith only [hx.1,L.positive],hx.2⟩,mem_univ _⟩

theorem seam_box (hx : x.1 = -1) : x ∈ L.e.target :=
  L.attached_box (by rw [hx]; constructor <;> norm_num)

end SheetStrip

end JSPPenrose.FixedProfileJet.ExhaustionData
