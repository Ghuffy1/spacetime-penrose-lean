import JSPPenrose.SmoothWindowFace

/-! Coordinate tests from a prescribed smooth wall. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


universe u
open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M} {f : M → ℝ} {p : M}
    {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {H A K V W U : Set M} {σ : HorizonSign} {k a b μ χ η ε Δ cap C κ : ℝ}

open NormalCollarData EmbeddedSurface EmbeddedSurface.UnitNormalField

variable [T2Space M]

open TopologicalSpace

variable {D E Z T G : Set M} {s t : ℝ}


open Function SmoothInitialData
namespace SmoothWindow
variable {c : SmoothCoordinateChart M} {g : M → ℝ}

variable {u v j : M → ℝ}

variable [SigmaCompactSpace M]


theorem Cut.lower (h : Cut f) (hs : ∀ p, f p = 0 → p ∈ Z → k ≤ lev data σ f p) :
    LowerFaceTest data σ.factor k (body f) Z := by
  intro c y hy hp hz
  have he : f (c.chart.symm y) = 0 := (h.front data).1.subset hp
  have hh : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 f (c.chart.symm y) := (h.smooth _).of_le (by simp)
  refine ⟨f ∘ c.chart.symm,c.scalar_contDiffAt_of_contMDiffAt_two _ hy hh,
    level_covector hy (hh.mdifferentiableAt (by norm_num)) (h.regular _ he),he,
    Eventually.of_forall (fun _ hx => hx),?_⟩
  rw [chartExpansion_intrinsic data σ.factor hy hh]
  exact hs _ he hz

structure Separates (B : ConnectedComponents (BoundaryPoint M) → HorizonSign)
    (σ : HorizonSign) (f : M → ℝ) : Prop extends Cut f where
  contains : assigned σ B ⊆ {p | f p < 0}
  avoids : Disjoint (body f) (assigned σ.opposite B)

theorem Separates.region [ConnectedSpace M] [NoncompactSpace M]
    (h : Separates B σ f) (data : SmoothInitialData M) (hu : body f ⊆ interior H) :
    SmoothRegionFor B σ H (body f) :=
  ⟨h.compact,hu,by rw [h.toCut.inside data]; exact h.contains,h.avoids,h.toCut.search_front data⟩

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
