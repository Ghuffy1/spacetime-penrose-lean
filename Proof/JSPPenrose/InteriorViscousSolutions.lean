import JSPPenrose.ViscousJangInteriorSmooth
import JSPPenrose.ViscousJangClassicalEquation

/-! Bounded classical solutions on arbitrary relatively compact open subsets of the interior. -/
noncomputable section
namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

open Manifold MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance interiorJangMeasurableSpace : MeasurableSpace M := borel M
local instance interiorJangBorelSpace : BorelSpace M := ⟨rfl⟩

theorem interior_viscous_solutions (data : SmoothInitialData M) (e : AsymptoticEnd M)
    {Ω : Set M} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hi : Ω ⊆ (𝓡∂ 3).interior M) :
    ∃ C ≥ (0:ℝ), ∀ ν l : ℝ, 0 < ν → 0 < l →
      ∃ u : M → ℝ, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u Ω ∧
        (∀ x ∈ Ω, |u x| ≤ C / l) ∧ ∀ x ∈ Ω,
        data.regularizedJang data.secondFundamentalForm l u x + ν * data.laplacian u x = 0 := by
  obtain ⟨C,hC,H⟩ := exists_viscous_jang_interior_smooth_solution data e ho hc
  refine ⟨C,hC,?_⟩
  intro ν l hn hl
  obtain ⟨v,hv,_,u,_,_,hu,he,hb⟩ := H ν l hn hl
  have hsub : Ω ⊆ Ω ∩ (𝓡∂ 3).interior M := fun _ h => ⟨h,hi h⟩
  exact ⟨u,hu.mono hsub,fun x hx => hb x (hsub hx),fun x hx =>
    classical_viscous_jang_equation_of_C2_representative data hc ho v ν l hv u
      (hu.of_le (by simp)) he x hx (hi hx)⟩

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
