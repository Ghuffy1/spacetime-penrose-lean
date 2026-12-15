import JSPPenrose.ReflectedEquation

/-! The negative pullback solves the first capillary equation for every even prescription on an invariant cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.SheetReflection
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
variable (R : SheetReflection data)

open ChartComparison

theorem interior_invariant {D : Set M} (h : R.map ⁻¹' D = D) :
    R.map ⁻¹' interior D = interior D := by rw [R.map.preimage_interior,h]

theorem classical_first {D : Set M} (hD : R.map ⁻¹' D = D)
    {F Z : M → ℝ} {n s τ : ℝ} (hZ : ∀ x, Z (R.map x) = Z x)
    (hF : ClassicalCapillaryFirstOn (dataAt data s) D Z F n 0 τ) :
    ClassicalCapillaryFirstOn (dataAt data s) D Z (fun p => -F (R.map p)) n 0 τ := by
  intro e
  obtain ⟨h,eq⟩ := hF (R.atlas e)
  refine ⟨h,?_⟩
  intro x hx hi
  let E := R.atlas e
  let d := dataAt data s
  let f := F ∘ E.chart.symm
  let g := e.metricInCoordinates d
  let G := E.metricInCoordinates d
  have ht : x ∈ E.chart.target := by unfold E; rwa [R.atlas_target]
  have hu : E.chart.symm x ∈ interior D := by
    change e.chart.symm x ∈ R.map ⁻¹' interior D
    rwa [R.interior_invariant hD]
  obtain ⟨reg,hh,balance⟩ := eq x ht hu
  have met : g =ᶠ[𝓝 x] G := by
    filter_upwards [e.chart.open_target.mem_nhds hx] with y hy
    exact (R.atlas_metric e hy).symm
  have tensor : E.tensorInCoordinates d x = -e.tensorInCoordinates d x := R.atlas_tensor_at e s hx
  refine ⟨reg.neg,?_,?_⟩
  · change heightResidual (profileLapse n)
      (WarpedGraph.gradientPairing g (fun y => -f y) (fun y => -f y) x) (h x) = _
    rw [mirror_pairing met.eq_of_nhds]
    exact hh.trans (hZ _)
  · rw [zero_mul,add_zero] at balance ⊢
    have rev := mirror_trace met tensor (profileLapse n) h f
    exact rev.trans ((congrArg Neg.neg balance).trans (mul_neg τ (f x)).symm)

end JSPPenrose.FixedProfileJet.SheetReflection
