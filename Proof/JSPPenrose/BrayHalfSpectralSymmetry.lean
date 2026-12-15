import JSPPenrose.BrayHalfSpectralMetric
import JSPPenrose.LevelMeanCurvatureVariation
import JSPPenrose.CoordinateConstraintLocality
import JSPPenrose.ReflectedAtlas
import JSPPenrose.LocalCoordinateScalarCurvature

/-! Symmetric positive supersolutions by reflection. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Spectrum
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open InteriorSobolevAlgebra
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Function TopologicalSpace
open scoped Manifold
open ManifoldMixedGraph ManifoldMixedGraph.IntrinsicLocalPDE

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {f g u q s : M → ℝ}

local instance BrayHalfSpectralSymmetryMeas : MeasurableSpace M := borel M
local instance BrayHalfSpectralSymmetryBorel : BorelSpace M := ⟨rfl⟩

open ManifoldMixedGraph.IntrinsicH1 Diffuse Diffuse.Capacity
open FixedProfileJet FixedProfileJet.ExhaustionData OuterAtlas
variable {R : SheetReflection D}



omit [T2Space M] in
theorem operator_pull (R : SheetReflection D) (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    {x : M} (hi : (𝓡∂ 3).IsInteriorPoint x) :
    conformalOperator D (f ∘ R.map) x = conformalOperator D f (R.map x) := by
  let e := interiorSmoothCoordinateChart x
  have hx : x ∈ e.chart.source := mem_interiorSmoothCoordinateChart_source hi
  let z := e.chart x
  have hz : z ∈ e.chart.target := e.chart.map_source hx
  have hr : z ∈ (R.atlas e).chart.target := by rw [R.atlas_target]; exact hz
  have hmap : (R.atlas e).chart.symm z = R.map x := by
    rw [R.atlas_inverse,e.chart.left_inv hx]
  have hg : (R.atlas e).metricInCoordinates D =ᶠ[𝓝 z] e.metricInCoordinates D :=
    by filter_upwards [e.chart.open_target.mem_nhds hz] with y hy
       exact R.atlas_metric e hy
  have hc : D.scalarCurvature (R.map x) = D.scalarCurvature x := by
    have h₁ := (R.atlas e).scalarCurvature_eq_coordinates D hr
    have h₂ := e.scalarCurvature_eq_coordinates D hz
    rw [hmap,coordinateScalarCurvature_congr hg] at h₁
    rw [e.chart.left_inv hx] at h₂
    exact h₁.trans h₂.symm
  have hl : D.laplacian f (R.map x) = D.laplacian (f ∘ R.map) x := by
    have h₁ := (R.atlas e).laplacian_eq_coordinates D f hf hr
    have h₂ := e.laplacian_eq_coordinates D (f ∘ R.map) (hf.comp R.smooth) hz
    rw [hmap] at h₁
    rw [e.chart.left_inv hx] at h₂
    rw [h₁,h₂]
    change coordinateLaplacian _ ((f ∘ R.map) ∘ e.chart.symm) _ = _
    simp only [coordinateLaplacian,tensorTrace,coordinateHessian,hg.eq_of_nhds,
      coordinateChristoffel_congr hg]
  rw [conformalOperator,conformalOperator,hl,potential,potential,hc]
  rfl

omit [T2Space M] in
theorem operator_add (D : SmoothInitialData M) (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g) (x : M) :
    conformalOperator D (fun y => f y + g y) x =
      conformalOperator D f x + conformalOperator D g x := by
  have hl : D.laplacian (fun y => f y + g y) x = D.laplacian f x + D.laplacian g x := by
    simpa only [neg_one_mul,sub_neg_eq_add] using D.laplacian_sub_smul f g hf hg (-1) x
  simp only [conformalOperator,hl]
  ring

theorem Positive.symmetric [CompactSpace M] (h : Positive D)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) (R : SheetReflection D) :
    ∃ (ψ : M → ℝ) (hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ ψ) (hp : ∀ x, 0 < ψ x),
      (∀ x, ψ (R.map x) = ψ x) ∧ ∀ x, 0 < (D.conformal ψ hs hp).scalarCurvature x := by
  obtain ⟨f,hf,hn,he⟩ := h.factor hi
  have hs := hf.add (hf.comp R.smooth)
  refine ⟨fun x => f x + f (R.map x),hs,fun x => add_pos (hn x) (hn _),fun x => ?_,
    psc_of_factor _ _ ?_⟩
  · simp only [R.twice,add_comm]
  intro x
  change 0 < conformalOperator D (fun x => f x + (f ∘ R.map) x) x
  rw [operator_add D hf (hf.comp R.smooth) x,operator_pull R hf (hi x)]
  exact add_pos (he x) (he _)

end JSPPenrose.BrayHalf.Spectrum
