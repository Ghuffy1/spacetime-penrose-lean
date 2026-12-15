import JSPPenrose.ExhaustionEndGeometry

/-! Zero extension across the moving faces preserves continuity and the original tensor-free trace wherever the extended field is nonzero. -/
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

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


variable {P}

def Solution.zeroFirst (u : P.Solution) := (P.cut u.r).indicator u.F

theorem Solution.continuous_zeroFirst (u : P.Solution) : Continuous u.zeroFirst := by
  have h := (P.cut_compact u.r).isClosed
  apply continuous_indicator
  · rw [h.frontier_eq]
    exact fun x hx => (u.equations.zero x hx).1
  rw [h.closure_eq]
  exact u.equations.first_regular.continuousOn

theorem Solution.zeroFirst_bound (u : P.Solution) {C : ℝ} (hC : 0 ≤ C)
    (bd : ∀ x ∈ P.cut u.r, |u.F x| ≤ C) (y : M) :
    |u.zeroFirst y| ≤ C := by
  by_cases hy : y ∈ P.cut u.r
  · simpa only [zeroFirst,indicator_of_mem hy] using bd y hy
  simpa [zeroFirst,hy] using hC

theorem Solution.zeroFirst_inside (u : P.Solution) (x : M) (hx : u.zeroFirst x ≠ 0) :
    x ∈ interior (P.cut u.r) := by
  by_cases h : x ∈ P.cut u.r
  · by_contra he
    apply hx
    rw [zeroFirst,indicator_of_mem h]
    exact (u.equations.zero x ⟨h,he⟩).1
  exact (hx (by simp [zeroFirst,h])).elim

theorem hessian_congr_near (metric : TensorField)
    {first second : SpatialPoint → ℝ} {point : SpatialPoint}
    (hequal : first =ᶠ[𝓝 point] second) :
    coordinateHessian metric first point = coordinateHessian metric second point := by
  have hfirst (index : SpatialIndex) :
      partialDerivative index first =ᶠ[𝓝 point] partialDerivative index second :=
    (hequal.fderiv (𝕜 := ℝ)).mono fun _ h => congrArg
      (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection index)) h
  have hsecond (i j : SpatialIndex) :
      partialDerivative i (partialDerivative j first) point =
        partialDerivative i (partialDerivative j second) point :=
    congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection i))
      ((hfirst j).fderiv_eq (𝕜 := ℝ))
  ext i j
  simp only [coordinateHessian, hsecond, fun index => (hfirst index).self_of_nhds]

theorem Solution.zeroFirst_trace (u : P.Solution) (e : SmoothCoordinateChart M)
    {y : SpatialPoint} (hy : y ∈ e.chart.target) (ht : e.tensorInCoordinates data y = 0)
    (hn : u.zeroFirst (e.chart.symm y) ≠ 0) :
    let g := e.metricInCoordinates data
    let f := u.zeroFirst ∘ e.chart.symm
    let j := chartFirstJet e data u.F u.Z
    ContDiffAt ℝ 2 f y ∧ (j y).2.2.2 = coordinateHessian g f y ∧
      traceValue (g y)⁻¹ 0 P.n P.positive (j y) = P.τ * f y := by
  intro g f j
  have hi := u.zeroFirst_inside _ hn
  have hr : ContinuousAt e.chart.symm y := e.chart.continuousAt_symm hy
  have eq : f =ᶠ[𝓝 y] u.F ∘ e.chart.symm := by
    filter_upwards [hr (isOpen_interior.mem_nhds hi)] with z hz
    exact indicator_of_mem (interior_subset hz) _
  obtain ⟨reg,tr⟩ := P.first_trace u e y hy ⟨hi,P.geom.interior _⟩
  refine ⟨reg.congr_of_eventuallyEq eq,(hessian_congr_near g eq).symm,?_⟩
  rw [ht,smul_zero] at tr
  rw [eq.eq_of_nhds]
  exact tr

end JSPPenrose.FixedProfileJet.ExhaustionData
