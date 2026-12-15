module
public import ScaleUniformInteriorValues
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter MeasureTheory Metric Set Manifold SmoothCoordinateChart FixedProfileJet CoupledWarp
open GradientPhase
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem relative_interior_affine_values_on_positive_patch
    (scale floor ceiling M₀ G ν V h : ℝ) (hs : 0 < scale) (hM : 0 ≤ M₀) (hG : 0 ≤ G)
    (hν : 0 < ν) (hV : 0 ≤ V) (hh : 0 < h) :
    ∃ α > (0:ℝ), α < 1 ∧ ∃ distortion > (0:ℝ), ∃ r₀ > (0:ℝ),
    ∃ C ≥ (0:ℝ), ∀ R, 0 < R → R ≤ r₀ → ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (D : Set M) (F Z : M → ℝ) (a τ : ℝ) (U : Set SpatialPoint) (center : SpatialPoint),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      IsOpen U → U ⊆ c.chart.target → closedBall center R ⊆ U →
      (∀ y ∈ U, c.chart.symm y ∈ interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y ∈ U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 1 z U → |a| ≤ 1 → SolvesFirstTrace D data F Z a scale τ hs →
      (∀ y ∈ closedBall center R, interiorTraceBoundsAt c data scale floor ceiling M₀ G ν V h
        distortion τ hs z f y) → hasAffineValueBounds f center R (C/R^α) α  := by
  obtain ⟨α,hα,hα1,e,he,r₀,hr₀,C,hC,values⟩ := relative_interior_affine_values (M:=M)
    scale floor ceiling M₀ G ν V h hs hM hG hν hV hh
  refine ⟨α,hα,hα1,e,he,r₀,hr₀,C,hC,?_⟩
  intro R hR hRmax c data D F Z a τ U center f z hU ht hOU hdom hF hz ha hfirst hgeo
  let W := (𝓡∂ 3).interior M
  have hW : IsOpen W := (𝓡∂ 3).isOpen_interior (M:=M) (n:=∞) (by simp)
  let c' : SmoothCoordinateChart M := {
    chart := c.chart.restrOpen W hW
    chart_smooth := c.chart_smooth.mono inter_subset_left
    inverse_smooth := c.inverse_smooth.mono inter_subset_left }
  have hint (x : M) (hx : x∈c'.chart.source) : (𝓡∂ 3).IsInteriorPoint x := hx.2
  have ht' : U⊆c'.chart.target := fun y hy => ⟨ht hy,(hdom y hy).2⟩
  exact values R hR hRmax c' data D F Z a τ U center hint hU ht' hOU hdom hF hz ha hfirst hgeo

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.relative_interior_affine_values_on_positive_patch
