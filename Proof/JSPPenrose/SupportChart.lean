import JSPPenrose.SupportPointwise
import JSPPenrose.InteriorC1ToC2

/-! A coordinate sublevel with the correct curvature supplies an intrinsic lower region at each contact. -/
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

theorem test_germ {g G K L : TensorField} {ψ : SpatialPoint → ℝ}
    (hg : g =ᶠ[𝓝 y] G) (hk : K y = L y) (hf : φ =ᶠ[𝓝 y] ψ) (s : ℝ) :
    levelTest g K s φ y = levelTest G L s ψ y := by
  have he : grad φ y = grad ψ y := funext fun i => grad_congr hf i
  have hh : coordinateHessian g φ y = coordinateHessian G ψ y := by
    have hd (i : SpatialIndex) : partialDerivative i φ =ᶠ[𝓝 y] partialDerivative i ψ :=
      hf.eventuallyEq_nhds.mono fun _ h => partialDerivative_congr h i
    ext i j
    simp only [coordinateHessian,coordinateChristoffel_congr hg,
      partialDerivative_congr hf,partialDerivative_congr (hd j)]
  rw [levelTest,levelTest,hg.eq_of_nhds,hk,he,hh]

theorem boundAt_of_chart_sublevel (hy : y ∈ c.chart.target)
    (hφ : ContDiffAt ℝ 2 φ y) (hv : grad φ y ≠ 0)
    (hi : ∀ᶠ z in 𝓝 y, φ z ≤ φ y → c.chart.symm z ∈ D)
    (he : chartExpansion data c s φ y ≤ k) : BoundAt data s k D (c.chart.symm y) := by
  let f := φ ∘ c.chart
  have hf : (f ∘ c.chart.symm) =ᶠ[𝓝 y] φ := by
    filter_upwards [c.chart.open_target.mem_nhds hy] with z hz
    exact congrArg φ (c.chart.right_inv hz)
  have hc := c.scalar_contMDiffAt_of_coordinate_contDiffAt f hy
    (hφ.congr_of_eventuallyEq hf)
  refine boundAt_of_sublevel hc ?_ ?_ ?_
  · intro hd
    apply hv
    funext i
    rw [show grad φ y i = partialDerivative i φ y from rfl,
      ← partialDerivative_congr hf,← c.coordinateVector_derivative i hy
        (hc.mdifferentiableAt (by norm_num)),hd]
    rfl
  · have ht := c.chart.map_target hy
    have hu : ∀ᶠ z in 𝓝 (c.chart.symm y), φ (c.chart z) ≤ φ y → c.chart.symm (c.chart z) ∈ D :=
      (show Tendsto c.chart (𝓝 (c.chart.symm y)) (𝓝 y) by
        simpa only [c.chart.right_inv hy] using (c.chart.continuousAt ht).tendsto).eventually hi
    filter_upwards [hu,c.chart.open_source.mem_nhds ht] with z hz hs h
    rw [← c.chart.left_inv hs]
    exact hz (h.trans_eq hf.eq_of_nhds)
  · rw [← chartExpansion_intrinsic data s hy hc]
    exact (test_germ (g:=c.metricInCoordinates data) (K:=c.tensorInCoordinates data)
      EventuallyEq.rfl rfl hf s).trans_le he

end JSPPenrose.FixedProfileJet.ExhaustionData
