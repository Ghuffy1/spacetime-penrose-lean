import JSPPenrose.WindowTraceShift

/-! The prescribed problem reduces to the ordinary future trapped region for smooth data on a compact sublevel. -/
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


def innerPoints (g : M → ℝ) := (𝓡∂ 3).boundary M ∩ body g

structure StrictEnds (data : SmoothInitialData M) (g : M → ℝ) : Prop extends Cut g where
  inner : ∀ z : BoundaryPoint M, g z ≤ 0 →
      data.boundaryUnitNormal.nullExpansion .future z < 0
  outer : ∀ p, g p = 0 → 0 < lev data .future g p

structure Competitor (data : SmoothInitialData M) (g : M → ℝ) (E : Set M) : Prop where
  compact : IsCompact E
  free : E ⊆ {p | g p < 0}
  encloses : innerPoints g ⊆ interior E
  smooth : SmoothSearchFront E
  trapped : ExpansionBound data 1 0 E

structure Outermost (data : SmoothInitialData M) (g f : M → ℝ) : Prop extends Cut f where
  free : body f ⊆ {p | g p < 0}
  encloses : innerPoints g ⊆ {p | f p < 0}
  marginal : ∀ p, f p = 0 → lev data .future f p = 0
  greatest : ∀ E, Competitor data g E → E ⊆ body f

def HasOutermost (data : SmoothInitialData M) : Prop :=
  ∀ g, StrictEnds data g → ∃ f, Outermost data g f

omit [T2Space M] in
theorem Upper.shift (h : Upper data σ u E) (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u) :
    ExpansionBound (shifted data σ hu) 1 0 E := by
  have hh : Upper (shifted data σ hu) .future (fun _ => 0) E := by
    intro p hp
    obtain ⟨f,hf,hr,hz,he,hk⟩ := h p hp
    exact ⟨f,hf,hr,hz,he,by rw [shifted_lev _ _ _ hr]; exact sub_nonpos.mpr hk⟩
  exact hh.expansion (fun _ _ => le_rfl)

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem Separates.points (h : Separates B σ g) : innerPoints g = assigned σ B := by
  apply Subset.antisymm
  · intro p hp
    exact (assigned_cover σ B hp.1).resolve_right (Set.disjoint_left.mp h.avoids hp.2)
  exact fun _ hp => ⟨assigned_boundary _ _ hp,(show g _ < 0 from h.contains hp).le⟩

theorem Problem.strict (h : Problem data B σ g u) : StrictEnds (shifted data σ h.level) g := by
  refine ⟨h.toCut,?_,?_⟩
  · intro z hz
    rw [shifted_boundary,sub_neg]
    obtain ⟨w,hw,he⟩ := h.toSeparates.points.subset (show z.val ∈ innerPoints g from ⟨z.property,hz⟩)
    exact h.inner z ((show w = z from Subtype.ext he) ▸ hw)
  intro p hp
  rw [shifted_lev _ _ _ (h.regular _ hp),sub_pos]
  exact h.outer p hp

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
