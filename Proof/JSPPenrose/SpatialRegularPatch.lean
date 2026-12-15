import JSPPenrose.SpatialFrameCutoff

/-! Perturbing by a regular affine parameter on a patch gives a regular ambient zero there. -/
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
variable [SigmaCompactSpace M] {c : SmoothCoordinateChart M} {g : M → ℝ}


def RegularOn (f : M → ℝ) (K : Set M) : Prop :=
  ∀ p ∈ K, f p = 0 → mvfderiv (I := 𝓡∂ 3) f p ≠ 0

omit [T2Space M] [SigmaCompactSpace M] in
theorem regular_from_chart {x : SpatialPoint} {φ : SpatialPoint → ℝ}
    (hx : x ∈ c.chart.target) (hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (he : (g ∘ c.chart.symm) =ᶠ[𝓝 x] φ) (hr : fderiv ℝ φ x ≠ 0) :
    mvfderiv (I := 𝓡∂ 3) g (c.chart.symm x) ≠ 0 := by
  intro hz
  apply hr
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis.ext
  intro i
  change fderiv ℝ φ x (EuclideanSpace.basisFun SpatialIndex ℝ i) = 0
  have ha := c.coordinateVector_derivative_of_eventuallyEq i hx
    (hs.mdifferentiable (by simp) _) he
  rw [hz,zero_apply] at ha
  simpa only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,
    spatialDirection,partialDerivative] using ha.symm

omit [SigmaCompactSpace M] in
theorem regular_patch {d : Index → M → ℝ} (hd : LocalFrame c K U d)
    (hi : K ⊆ c.chart.source) (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    {v : Affine} (hv : ∀ x ∈ c.chart.target, translate (f ∘ c.chart.symm) v x = 0 →
      fderiv ℝ (translate (f ∘ c.chart.symm) v) x ≠ 0) :
    RegularOn (finiteScalarPerturbation f d (coeff v)) K := by
  let F := finiteScalarPerturbation f d (coeff v)
  intro p hp hz
  have hcp := hi hp
  have hy := c.chart.map_source hcp
  have he : (F ∘ c.chart.symm) =ᶠ[𝓝 (c.chart p)] translate (f ∘ c.chart.symm) v := by
    have ht : Tendsto c.chart.symm (𝓝 (c.chart p)) (𝓝 p) :=
      by simpa only [c.chart.left_inv hcp] using (c.chart.continuousAt_symm hy).tendsto
    filter_upwards [ht.eventually (hd.2.2 p hp),c.chart.open_target.mem_nhds hy] with z hz ht
    simp only [Function.comp_apply,F,finiteScalarPerturbation,hz,coeff_frame,translate,
      c.chart.right_inv ht]
  have he' : translate (f ∘ c.chart.symm) v (c.chart p) = 0 := by
    rw [← he.eq_of_nhds,Function.comp_apply,c.chart.left_inv hcp]
    exact hz
  have hm := regular_from_chart hy (finiteScalarPerturbation_smooth hf hd.1 _)
    he (hv _ hy he')
  rwa [c.chart.left_inv hcp] at hm

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
