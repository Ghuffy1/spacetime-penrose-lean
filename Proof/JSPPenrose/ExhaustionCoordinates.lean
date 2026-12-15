import JSPPenrose.PhysicalExhaustion

/-! Uniform control in coordinates on a fixed compact region as the cut radii increase. -/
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
variable [T2Space M]
variable (P : ExhaustionData data)


theorem uniform_chart (e : SmoothCoordinateChart M) {K : Set SpatialPoint} (hc : IsCompact K)
    (ht : K ⊆ e.chart.target) :
    ∃ H > (0:ℝ), ∃ L : ℝ, ∀ u : P.Solution, L ≤ u.r → ∀ y ∈ K,
      e.chart.symm y ∈ interior (P.cut u.r) ∧
      ContDiffAt ℝ 2 (u.F ∘ e.chart.symm) y ∧ ContDiffAt ℝ 1 (u.Z ∘ e.chart.symm) y ∧
      |u.F (e.chart.symm y)| ≤ H ∧ |u.Z (e.chart.symm y)| ≤ H ∧
      ‖fderiv ℝ (u.F ∘ e.chart.symm) y‖ ≤ H ∧ ‖fderiv ℝ (u.Z ∘ e.chart.symm) y‖ ≤ H := by
  obtain ⟨C,hC,L,bd⟩ := P.uniform_on_compact
    (hc.image_of_continuousOn (e.chart.continuousOn_symm.mono ht))
  obtain ⟨B,_,grad⟩ := PreparedHolderProblem.compact_coordinate_first data e hc ht C hC.le
  refine ⟨max C B,hC.trans_le (le_max_left _ _),L,?_⟩
  intro u hu y hy
  obtain ⟨hit,size⟩ := bd u hu
  have hi := hit (mem_image_of_mem e.chart.symm hy)
  have ne := mem_interior_iff_mem_nhds.mp hi
  have hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 u.F (e.chart.symm y) :=
    u.equations.first_regular.contMDiffAt ne
  have hz : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 u.Z (e.chart.symm y) :=
    u.equations.second_regular.contMDiffAt ne
  obtain ⟨f,z,g,k⟩ := size _ (mem_image_of_mem e.chart.symm hy)
  refine ⟨hi,e.scalar_contDiffAt_of_contMDiffAt_two _ (ht hy) hf,
    e.scalar_contDiffAt_of_contMDiffAt_one _ (ht hy) hz,
    f.trans (le_max_left _ _),z.trans (le_max_left _ _),?_,?_⟩
  · simpa only [_root_.gradient,LinearIsometryEquiv.norm_map] using
      (grad u.F y hy (hf.mdifferentiableAt (by norm_num)) g).trans (le_max_right C B)
  simpa only [_root_.gradient,LinearIsometryEquiv.norm_map] using
    (grad u.Z y hy (hz.mdifferentiableAt one_ne_zero) k).trans (le_max_right C B)

end JSPPenrose.FixedProfileJet.ExhaustionData
