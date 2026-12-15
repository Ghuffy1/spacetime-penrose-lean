import JSPPenrose.SurfaceLabel

/-! Invariance of the vertical coordinate under local changes of surface labels. -/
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

theorem label_strip_norm (data : SmoothInitialData M) {f : ℝ × X → M} {j : S → X}
    (hj : MDifferentiableAt (𝓡 2) (𝓡 2) j x.2)
    (hf : MDifferentiableAt 𝓟₃ (𝓡∂ 3) f (x.1,j x.2))
    (v : ℝ × SurfacePoint) :
    stripNorm data (f ∘ Prod.map id j) x v =
      stripNorm data f (x.1,j x.2) (v.1,mfderiv (𝓡 2) (𝓡 2) j x.2 v.2) := by
  have hh : MDifferentiableAt 𝓟₃ 𝓟₃ (Prod.map id j) x :=
    mdifferentiableAt_id.prodMap hj
  unfold stripNorm
  have hc : MDifferentiableAt 𝓟₃ (𝓡∂ 3) f (Prod.map id j x) := hf
  rw [mfderiv_comp x hc hh,mfderiv_prodMap mdifferentiableAt_id hj,mfderiv_id]
  rfl

namespace SurfaceLabel
variable (a : SurfaceLabel S X)

def product : OpenPartialHomeomorph (ℝ × S) (ℝ × X) := (OpenPartialHomeomorph.refl ℝ).prod a.j

theorem prod_src (x : ℝ × S) : x ∈ a.product.source :=
  ⟨mem_univ _,a.source.symm ▸ mem_univ _⟩

theorem prod_tgt {x : ℝ × X} (h : x.2 ∈ a.j.target) : x ∈ a.product.target := ⟨mem_univ _,h⟩

theorem prod_forward : ContMDiff 𝓟₃ 𝓟₃ ∞ a.product :=
  contMDiff_id.prodMap a.forward

theorem prod_backward : ContMDiffOn 𝓟₃ 𝓟₃ ∞ a.product.symm a.product.target :=
  contMDiff_id.contMDiffOn.prodMap a.backward

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem lift_turn (e : OpenPartialHomeomorph M (ℝ × S)) :
    stripTurn (e.trans a.product) = stripTurn e := by
  ext1 p
  change e.symm (-2-(e p).1,a.j.symm (a.j (e p).2)) = _
  rw [a.inv]
  rfl

end SurfaceLabel

end JSPPenrose.FixedProfileJet.ExhaustionData
