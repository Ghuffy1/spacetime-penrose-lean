import JSPPenrose.HessianPointLimit

/-! The Hessian of the fixed reference solution is bounded on a compact interior patch. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance HessianErrorGrowthMeas : MeasurableSpace M := borel M
local instance HessianErrorGrowthBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian
variable [ConnectedSpace M]

def coordinateHessianEnergy (e : SmoothCoordinateChart M) (i : ℝ × A.Input) :=
  weakHessianSquare (classicalSecond (A.chartScalar e i))

theorem hessian_energy_continuous (e : SmoothCoordinateChart M) (i : ℝ × A.Input)
    {D : Set SpatialPoint} (ht : D ⊆ e.chart.target)
    (hi : ∀ x ∈ D, e.chart.symm x ∈ interior A.cut) :
    ContinuousOn (A.coordinateHessianEnergy e i) D := by
  unfold coordinateHessianEnergy weakHessianSquare
  apply continuousOn_finsetSum
  intro k _
  apply continuousOn_finsetSum
  intro l _ x hx
  exact ((classical_second_continuous (A.chart_scalar_regular e i (ht hx) (hi x hx)) k l).pow 2).continuousWithinAt

theorem hessian_error_continuous (e : SmoothCoordinateChart M) (i j : ℝ × A.Input)
    {D : Set SpatialPoint} (ht : D ⊆ e.chart.target)
    (hi : ∀ x ∈ D, e.chart.symm x ∈ interior A.cut) :
    ContinuousOn (A.hessianError e i j) D := by
  unfold hessianError weakHessianSquare
  apply continuousOn_finsetSum
  intro k _
  apply continuousOn_finsetSum
  intro l _ x hx
  have hc (m : ℝ × A.Input) := classical_second_continuous
    (A.chart_scalar_regular e m (ht hx) (hi x hx)) k l
  exact (((hc j).sub (hc i)).pow 2).continuousWithinAt

theorem hessian_energy_le_error (e : SmoothCoordinateChart M) (i j : ℝ × A.Input)
    (x : SpatialPoint) :
    A.coordinateHessianEnergy e j x ≤
      2 * A.hessianError e i j x + 2 * A.coordinateHessianEnergy e i x := by
  unfold coordinateHessianEnergy hessianError weakHessianSquare
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  dsimp only
  nlinarith only [sq_nonneg (classicalSecond (A.chartScalar e j) k l x -
    2 * classicalSecond (A.chartScalar e i) k l x)]

def sourceError (e : SmoothCoordinateChart M) (i j : ℝ × A.Input) (x : SpatialPoint) : ℝ :=
  |e.weightedSource data (A.responseSource j.1 j.2) x -
   e.weightedSource data (A.responseSource i.1 i.2) x|

theorem source_error_bound (e : SmoothCoordinateChart M) (i : ℝ × A.Input)
    {D : Set SpatialPoint} (hc : IsCompact D) (ht : D ⊆ e.chart.target)
    (hi : ∀ x ∈ D, e.chart.symm x ∈ interior A.cut)
    (B : ℝ) (hb : 0 ≤ B) (hp : i.1 ∈ Icc (0:ℝ) 4) (hbi : ‖i.2‖ ≤ B) :
    ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∀ j : ℝ × A.Input, j.1 ∈ Icc (0:ℝ) 4 →
      ‖j.2‖ ≤ B → ∀ x ∈ D, A.sourceError e i j x ≤ C + K * A.hessianError e i j x := by
  obtain ⟨W,hW,load⟩ := A.response_chart_source_bound B hb e hc ht
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn (A.hessian_energy_continuous e i ht hi)
  refine ⟨W * (2+3*|L|),by positivity,2*W,by positivity,?_⟩
  intro j hj hbj x hx
  have lim : A.coordinateHessianEnergy e i x ≤ |L| :=
    (le_abs_self _).trans ((hL x hx).trans (le_abs_self _))
  have bd (m : ℝ × A.Input) (hm : m.1 ∈ Icc (0:ℝ) 4) (hbm : ‖m.2‖ ≤ B) :
      |e.weightedSource data (A.responseSource m.1 m.2) x| ≤ W * (1 + A.coordinateHessianEnergy e m x) :=
    load m.1 hm m.2 hbm x hx (hi x hx)
  apply le_trans ((abs_sub _ _).trans (add_le_add (bd j hj hbj) (bd i hp hbi)))
  nlinarith only [mul_le_mul_of_nonneg_left lim hW.le,
    mul_le_mul_of_nonneg_left (A.hessian_energy_le_error e i j x) hW.le]

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
