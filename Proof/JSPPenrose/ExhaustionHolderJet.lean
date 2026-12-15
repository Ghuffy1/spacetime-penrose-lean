import JSPPenrose.LocalHolderFinite
import JSPPenrose.ExhaustionFirstHolder
import JSPPenrose.ExhaustionBulkPoint

/-! Local Hölder bounds for all entries of the coordinate jet including the Christoffel corrections. -/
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

theorem JetConvergence.holder_zero {u : ℕ → SpatialPoint → ℝ} {f : SpatialPoint → ℝ}
    {R : ℝ} (h : JetConvergence u f R) (hr : 0 < R) :
    HolderAtZero (_root_.gradient f) := by
  obtain ⟨C,α,hα,hh⟩ := h.holder (half_lt_self hr)
  exact ⟨_,closedBall_mem_nhds _ (half_pos hr),C,α,hα,hh⟩

theorem LocalLimit.holder_jet (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {R : ℝ} (hR : 0 < R) (ht : closedBall (0:SpatialPoint) R ⊆ c.chart.target)
    (hf : JetConvergence (fun n => (G.u n).F ∘ c.chart.symm) (G.F ∘ c.chart.symm) R)
    (hz : JetConvergence (fun n => (G.u n).Z ∘ c.chart.symm) (G.Z ∘ c.chart.symm) R) :
    HolderAtZero (chartFirstJet c data G.F G.Z) := by
  let f := G.F ∘ c.chart.symm
  let z := G.Z ∘ c.chart.symm
  have a := hf.holder_zero hR
  have b := hz.holder_zero hR
  have partials {v : SpatialPoint → ℝ} (h : HolderAtZero (_root_.gradient v)) (k : SpatialIndex) :
      HolderAtZero (partialDerivative k v) := by
    simpa only [gradient_coordinate_apply] using h.component k
  have second (k l : SpatialIndex) : HolderAtZero (classicalSecond f k l) := by
    exact partials (G.first_holder c hR ht hf hz k) l
  have h0 := ht (mem_closedBall_self hR.le)
  have co (j k l : SpatialIndex) :
      HolderAtZero (fun x => coordinateChristoffel (c.metricInCoordinates data) x j k l) :=
    holder_of_C1 ((contDiffAt_coordinateChristoffel (c.metricInCoordinates_contDiffAt data h0)
      (c.metricInCoordinates_posDef data h0).det_pos.ne' j k l).of_le (by simp))
  have cov : HolderAtZero (coordinateHessian (c.metricInCoordinates data) f) := by
    apply holder_matrix
    intro k l
    exact (second l k).sub (holder_sum Finset.univ (fun j => (co j k l).mul (partials a j)))
  have val : HolderAtZero z := holder_of_C1
    (hz.regular.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR)))
  exact val.pair ((holder_pi (f := fun x k => partialDerivative k z x) (partials b)).pair
    ((holder_pi (f := fun x k => partialDerivative k f x) (partials a)).pair cov))

end JSPPenrose.FixedProfileJet.ExhaustionData
