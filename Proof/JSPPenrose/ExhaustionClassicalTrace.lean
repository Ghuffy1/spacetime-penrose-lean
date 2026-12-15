import JSPPenrose.PreparedStrictLimit

/-! Recover the exact coordinate capillary trace on the moving domains from their intrinsic first equation. -/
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


theorem classical_first (u : P.Solution) :
    ClassicalCapillaryFirstOn data (P.cut u.r) u.Z u.F P.n 0 P.τ := by
  intro c
  let g := c.metricInCoordinates data
  let f := u.F ∘ c.chart.symm
  let h := fun y => profileHeight P.n P.positive (u.Z (c.chart.symm y),
    CoupledWarp.positiveMatrixFrame ((g y)⁻¹) (_root_.gradient f y))
  refine ⟨h,?_⟩
  intro x hx hi
  have reg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 u.F (c.chart.symm x) :=
    u.equations.first_regular.contMDiffAt (mem_interior_iff_mem_nhds.mp hi)
  refine ⟨c.scalar_contDiffAt_of_contMDiffAt_two _ hx reg,?_,?_⟩
  · have eq := profileHeight_equation P.n P.positive
      (u.Z (c.chart.symm x), CoupledWarp.positiveMatrixFrame ((g x)⁻¹) (_root_.gradient f x))
    rw [frame_coordinate_norm_sq g f (c.metricInCoordinates_posDef data hx)] at eq
    exact eq
  have tr : intrinsicFirstTrace data u.F u.Z 1 P.n P.positive (c.chart.symm x) =
      P.τ * u.F (c.chart.symm x) := u.equations.first_equation hi
  have eq : CapillaryTrace.traceValue data u.Z u.F P.n P.positive (c.chart.symm x) =
      P.τ * u.F (c.chart.symm x) := by
    simpa only [intrinsicFirstTrace,one_mul,CapillaryTrace.traceValue,CapillaryTrace.correction,
      CapillaryTrace.height,CapillaryTrace.slopeNormSq,CapillaryTrace.fluxWeight] using! tr
  rw [c.capillary_trace_eq_chart data u.Z u.F P.n P.positive hx reg] at eq
  rw [zero_mul,add_zero]
  exact eq

end JSPPenrose.FixedProfileJet.ExhaustionData
