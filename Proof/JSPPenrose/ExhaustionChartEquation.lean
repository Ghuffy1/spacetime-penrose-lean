import JSPPenrose.ExhaustionTraceAtZero

/-! The chart contraction for every classical first field at physical parameter zero, including the limit. -/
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


open CompactFlatHessian

def ChartEquation (c : SmoothCoordinateChart M) (f z : SpatialPoint → ℝ) (x : SpatialPoint) : Prop :=
  let g := c.metricInCoordinates data
  let a := capillaryPrincipal P.n P.positive g z f
  ContDiffAt ℝ 2 f x ∧ ContDiffAt ℝ 1 z x ∧
    weakPrincipalValue a (classicalSecond f) x =
      capillaryLower g (c.tensorInCoordinates data) a f (capillaryWeight P.n P.positive g z f x) P.τ x

theorem chart_equation (c : SmoothCoordinateChart M) (F Z : M → ℝ)
    {x : SpatialPoint} (hx : x ∈ c.chart.target)
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm x))
    (hz : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z (c.chart.symm x))
    (tr : intrinsicFirstTrace data F Z 1 P.n P.positive (c.chart.symm x) = P.τ * F (c.chart.symm x)) :
    P.ChartEquation c (F ∘ c.chart.symm) (Z ∘ c.chart.symm) x := by
  let g := c.metricInCoordinates data
  let f := F ∘ c.chart.symm
  let h := fun y => profileHeight P.n P.positive (Z (c.chart.symm y),
    CoupledWarp.positiveMatrixFrame ((g y)⁻¹) (_root_.gradient f y))
  have eq : CapillaryTrace.traceValue data Z F P.n P.positive (c.chart.symm x) =
      P.τ * F (c.chart.symm x) := by
    simpa only [intrinsicFirstTrace,one_mul,CapillaryTrace.traceValue,CapillaryTrace.correction,
      CapillaryTrace.height,CapillaryTrace.slopeNormSq,CapillaryTrace.fluxWeight] using! tr
  rw [c.capillary_trace_eq_chart data Z F P.n P.positive hx hf] at eq
  have scalar := c.scalar_contDiffAt_of_contMDiffAt_two F hx hf
  have pos := c.metricInCoordinates_posDef data hx
  have ht := profileHeight_equation P.n P.positive
    (Z (c.chart.symm x), CoupledWarp.positiveMatrixFrame ((g x)⁻¹) (_root_.gradient f x))
  rw [frame_coordinate_norm_sq g f pos] at ht
  exact ⟨scalar,c.scalar_contDiffAt_of_contMDiffAt_one Z hx hz,
    capillary_contraction P.n P.positive g _ (Z ∘ c.chart.symm) f h x P.τ pos scalar ht eq⟩

variable {P}

theorem LocalLimit.all_chart_equations (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {K : Set SpatialPoint} (hc : IsCompact K) (ht : K ⊆ c.chart.target) :
    (∀ x ∈ K, P.ChartEquation c (G.F ∘ c.chart.symm) (G.Z ∘ c.chart.symm) x) ∧
    ∀ᶠ i in atTop, ∀ x ∈ K, P.ChartEquation c ((G.u i).F ∘ c.chart.symm)
      ((G.u i).Z ∘ c.chart.symm) x := by
  obtain ⟨hf,eq⟩ := G.first_equation
  refine ⟨fun x hx => P.chart_equation c G.F G.Z (ht hx) (hf _) (G.regular.2 _) (eq _),?_⟩
  filter_upwards [G.inside (hc.image_of_continuousOn (c.chart.continuousOn_symm.mono ht))] with i hi
  intro x hx
  have h := hi (mem_image_of_mem _ hx)
  have ne := mem_interior_iff_mem_nhds.mp h
  exact P.chart_equation c (G.u i).F (G.u i).Z (ht hx)
    ((G.u i).equations.first_regular.contMDiffAt ne)
    ((G.u i).equations.second_regular.contMDiffAt ne) ((G.u i).equations.first_equation h)

end JSPPenrose.FixedProfileJet.ExhaustionData
