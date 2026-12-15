import JSPPenrose.TraceIntrinsicExpansion

/-! Testing an expansion bound at a local maximum of an intrinsic defining function. -/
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

theorem ExpansionBound.chart_maximum (h : ExpansionBound data s k D)
    (hy : y ∈ c.chart.target) (hp : c.chart.symm y ∈ D)
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f (c.chart.symm y))
    (hreg : mvfderiv (I:=𝓡∂ 3) f (c.chart.symm y) ≠ 0)
    (hm : IsLocalMaxOn f D (c.chart.symm y)) :
    data.levelMeanCurvature f (c.chart.symm y) + s * data.levelTensorTrace f (c.chart.symm y) ≤ k := by
  have hf' := c.scalar_contDiffAt_of_contMDiffAt_two f hy hf
  have hreg' := level_covector hy (hf.mdifferentiableAt (by norm_num)) hreg
  rw [← chartExpansion_intrinsic data s hy hf,← chartExpansion_shift _ _ _ _ (f (c.chart.symm y))]
  refine h c y hy hp _ (hf'.sub contDiffAt_const) ?_ (sub_self _) ?_
  · have hgrad : grad (fun z => (f ∘ c.chart.symm) z - f (c.chart.symm y)) y =
        grad (f ∘ c.chart.symm) y := by
      funext i
      unfold grad partialD
      rw [fderiv_sub_const]
    exact hgrad.trans_ne hreg'
  · have h' : ∀ᶠ z in 𝓝 (c.chart.symm y), z ∈ D → f z ≤ f (c.chart.symm y) :=
      eventually_nhdsWithin_iff.mp hm
    exact ((c.chart.continuousAt_symm hy).eventually h').mono fun _ hz hd => sub_nonpos.mpr (hz hd)

theorem ExpansionBound.maximum (h : ExpansionBound data s k D)
    (hi : (𝓡∂ 3).IsInteriorPoint p) (hp : p ∈ D)
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f p)
    (hreg : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) (hm : IsLocalMaxOn f D p) :
    data.levelMeanCurvature f p + s * data.levelTensorTrace f p ≤ k := by
  let c := interiorSmoothCoordinateChart p
  have hc : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hi
  have he := c.chart.left_inv hc
  simpa only [he] using h.chart_maximum (c:=c) (f:=f) (c.chart.map_source hc)
    (by rwa [he]) (by rwa [he]) (by rwa [he]) (by rwa [he])

end JSPPenrose.FixedProfileJet.ExhaustionData
