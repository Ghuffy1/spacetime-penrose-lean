import JSPPenrose.SupportFreeBoundary
import JSPPenrose.SupportSmoothEnclosure

/-! A smooth free face of the largest support region has exactly the prescribed signed expansion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison


open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Exterior
variable {c : SmoothCoordinateChart M} {f : M → ℝ} {y : SpatialPoint}
  {s k : ℝ} {Ω D : Set M} {p : M}

variable {E K : Set M} {φ : SpatialPoint → ℝ}

variable [T2Space M]

theorem supportRegion_inner (hK : IsClosed K) (hn : K ∈ 𝓝 p) (hi : (𝓡∂ 3).IsInteriorPoint p)
    (hb : p ∈ frontier (supportRegion data s k K))
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f p)
    (hv : mvfderiv (I:=𝓡∂ 3) f p ≠ 0)
    (he : ∀ᶠ z in 𝓝 p, f z ≤ f p → z ∈ supportRegion data s k K) :
    k ≤ data.levelMeanCurvature f p + s * data.levelTensorTrace f p := by
  let c := interiorSmoothCoordinateChart p
  have hc : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hi
  have hy := c.chart.map_source hc
  have h' : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f (c.chart.symm (c.chart p)) := by rwa [c.chart.left_inv hc]
  have ha := chartExpansion_intrinsic data s hy h'
  rw [c.chart.left_inv hc] at ha
  rw [← ha]
  refine supportRegion_inner_chart hK hy (by rwa [c.chart.left_inv hc])
    (by rwa [c.chart.left_inv hc]) (c.scalar_contDiffAt_of_contMDiffAt_two f hy h')
    (level_covector hy (h'.mdifferentiableAt (by norm_num)) (by rwa [c.chart.left_inv hc])) ?_
  have he' : ∀ᶠ z in 𝓝 (c.chart.symm (c.chart p)), f z ≤ f (c.chart.symm (c.chart p)) →
      z ∈ supportRegion data s k K := by rwa [c.chart.left_inv hc]
  exact (c.chart.continuousAt_symm hy).eventually he'

theorem supportRegion_smooth_expansion {S : ClosedSurface M} {I : Set M}
    (hK : IsClosed K) (C : CompactEnclosure S I)
    (hr : closure (interior C.region) = C.region) (hb : frontier C.region = S.carrier)
    (hi : ∀ q : S.carrier, (𝓡∂ 3).IsInteriorPoint (q:M)) (σ : HorizonSign)
    (h : C.region = supportRegion data σ.factor k K)
    (q : S.carrier) (hq : K ∈ 𝓝 q.val) :
    (C.outwardNormal data hr hb hi).nullExpansion σ q = k := by
  apply le_antisymm
  · apply (support_iff_nullExpansion data C hr hb hi σ k).mp _ q
    rw [h]
    exact supportRegion_bound _ _ _ _
  obtain ⟨f,hf⟩ := support_enclosure_local C hr hb hi q
  rw [canonical_enclosure_expansion_at_of_local_defining S data I C hr hb hi f q hf σ]
  obtain ⟨h₁,h₂,_,h₄⟩ := hf.self_of_nhds
  apply supportRegion_inner hK hq (hi q) (by rw [← h,hb]; exact q.property)
    (h₁.of_le (by norm_num)) h₂
  rw [← h]
  exact hf.mono fun _ hz hl => hz.2.2.1.mpr (hl.trans_eq (h₄.mp q.property))

end JSPPenrose.FixedProfileJet.ExhaustionData
