import JSPPenrose.BrayHalfSpectralSymmetry
import JSPPenrose.BrayHalfTorusObstruction
import JSPPenrose.CoordinateScalarGeometry
import JSPPenrose.AdaptedSurfaceNormal

/-! An odd regular level in the fixed locus of a reflection is minimal. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Spectrum
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open InteriorSobolevAlgebra
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Function TopologicalSpace
open scoped Manifold
open ManifoldMixedGraph ManifoldMixedGraph.IntrinsicLocalPDE

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {f g u q s : M → ℝ}

local instance BrayHalfFixedLevelMeas : MeasurableSpace M := borel M
local instance BrayHalfFixedLevelBorel : BorelSpace M := ⟨rfl⟩

open ManifoldMixedGraph.IntrinsicH1 Diffuse Diffuse.Capacity
open FixedProfileJet FixedProfileJet.ExhaustionData OuterAtlas
variable {R : SheetReflection D}



variable {A C : Set M} {j : M → M}

structure MirrorLevel (j : M → M) (A : Set M) (f : M → ℝ) : Prop where
  compact : IsCompact A
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f
  regular : ∀ x ∈ A, mvfderiv (I := 𝓡∂ 3) f x ≠ 0
  fix : ∀ x ∈ A, j x = x
  odd : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, f (j y) = -f y
  isolated : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, f y = 0 → y ∈ A

omit [T2Space M] in
theorem mean_neg (D : SmoothInitialData M) (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (x : M) :
    D.levelMeanCurvature (-f) x = -D.levelMeanCurvature f x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  have hl : D.laplacian (-f) x = -D.laplacian f x := by
    simpa only [neg_one_mul,zero_add] using! D.laplacian_affine f hf 0 (-1) x
  have hh (v w : SpatialTangent x) : D.hessianTensor (-f) x v w = -D.hessianTensor f x v w := by
    simpa only [neg_one_mul,zero_add] using! D.hessianTensor_affine f hf 0 (-1) x v w
  rw [SmoothInitialData.levelMeanCurvature,SmoothInitialData.levelMeanCurvature,hl,hh,
    D.gradient_neg,D.tangentNorm_neg,D.unitGradient_neg,map_neg,map_neg,neg_apply]
  ring

omit [T2Space M] in
theorem MirrorLevel.minimal (h : MirrorLevel R.map A f) (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) :
    Surf.MinimalLevel D A f := by
  refine ⟨h.compact,h.smooth,h.regular,fun x hx => ?_,fun x hx => ?_,h.isolated⟩
  · have hc := (h.odd x hx).self_of_nhds
    rw [h.fix x hx] at hc
    linarith only [hc]
  let e := interiorSmoothCoordinateChart x
  have hs : x ∈ e.chart.source := mem_interiorSmoothCoordinateChart_source (hi x)
  let z := e.chart x
  have hz : z ∈ e.chart.target := e.chart.map_source hs
  have hr : z ∈ (R.atlas e).chart.target := by rw [R.atlas_target]; exact hz
  have hmap : (R.atlas e).chart.symm z = x := by
    rw [R.atlas_inverse,e.chart.left_inv hs,h.fix x hx]
  have hg : (R.atlas e).metricInCoordinates D =ᶠ[𝓝 z] e.metricInCoordinates D := by
    filter_upwards [e.chart.open_target.mem_nhds hz] with y hy
    exact R.atlas_metric e hy
  have hu : (f ∘ (R.atlas e).chart.symm) =ᶠ[𝓝 z] ((-f) ∘ e.chart.symm) := by
    have ha : ∀ᶠ y in 𝓝 (e.chart.symm z), f (R.map y) = -f y := by
      rw [e.chart.left_inv hs]
      exact h.odd x hx
    filter_upwards [(e.chart.continuousAt_symm hz).eventually ha] with y hy
    exact hy
  have he := (R.atlas e).scalarGeometry_eq_of_coordinate_germs e D D f (-f)
    h.smooth h.smooth.neg hr hz hg hu
  rw [hmap,e.chart.left_inv hs] at he
  obtain ⟨hl,hn,hh⟩ := he
  have heq : D.levelMeanCurvature f x = D.levelMeanCurvature (-f) x := by
    rw [SmoothInitialData.levelMeanCurvature,SmoothInitialData.levelMeanCurvature,hl,hh,hn]
  rw [mean_neg D h.smooth] at heq
  linarith only [heq]

def conformalReflection (R : SheetReflection D)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hp : ∀ x, 0 < f x) (he : ∀ x, f (R.map x) = f x) :
    SheetReflection (D.conformal f hf hp) where
  map := R.map
  twice := R.twice
  smooth := R.smooth
  metric := fun x v w => by rw [D.conformal_metric_inner,D.conformal_metric_inner,R.metric,he]
  tensor := fun x v w => by
    rw [D.conformal_secondFundamentalForm,D.conformal_secondFundamentalForm,R.tensor,he,mul_neg]

end JSPPenrose.BrayHalf.Spectrum
