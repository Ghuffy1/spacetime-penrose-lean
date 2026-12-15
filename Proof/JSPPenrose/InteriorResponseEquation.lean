import JSPPenrose.ResponsePhysicalGraph
import JSPPenrose.ResponseStateHolder
import JSPPenrose.LinearChartEquation

/-! The actual variational response, on a fixed interior ball, has the signed density obtained by differentiating its drift. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance InteriorResponseEquationMeas : MeasurableSpace M := borel M
local instance InteriorResponseEquationBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian NonlinearEvans EllipticPdes.Embedding
variable [ConnectedSpace M]

theorem interior_response_equation (e : SmoothCoordinateChart M)
    (hint : ∀ q ∈ e.chart.source, (𝓡∂ 3).IsInteriorPoint q)
    {p : SpatialPoint} {R : ℝ} (hr : 0 < R)
    (ht : closedBall p R ⊆ e.chart.target)
    (hi : ∀ x ∈ closedBall p R, e.chart.symm x ∈ interior A.cut)
    (s : ℝ) (Z : A.Input) {ell M₀ : ℝ} {K α : ℝ≥0} (ha : 0 < α)
    (mat : ChartMatrixBounds (ball p R) (A.responseMatrix e s Z) ell M₀ K α) :
    Nonempty (LinearChartEquation (ball p R) ((A.nextField s Z).val.val ∘ e.chart.symm)
      (A.responseMatrix e s Z) (A.coordinateResponse e s Z)) := by
  let V := ball p R
  let C := closedBall p R
  let Y := (A.nextField s Z).val.val
  let P := A.responseMatrix e s Z
  let S := e.weightedSource data (A.responseSource s Z)
  let D := e.weightedDrift data (A.responseDrift s Z)
  let d := dataAt data s
  let arg := A.input s (A.scalar s Z).val Z.val.val
  obtain ⟨hc,est,u,eq,rep⟩ := (A.solve_spec s (A.decode Z)).second
  obtain ⟨g,hg,v,weak⟩ := physical_response_graph (data := d) (p := arg) Y hc est u eq isOpen_interior
    rep e hint (V := V) isOpen_ball (isCompact_closedBall p R) ⟨p,mem_closedBall_self hr.le⟩
    ball_subset_closedBall ht (fun {x} hx => hi x hx)
  have cont : ContinuousOn S C := ((e.volumeDensity_continuousOn data).mono ht).mul
    ((A.response_source_continuous s Z).comp (e.chart.continuousOn_symm.mono ht) (fun x hx => hi x hx))
  obtain ⟨hdiv,parts⟩ := frozen_coordinate_drift_integration p R D
    (fun x hx => A.response_drift_regular e s Z (ht hx) (hi x hx))
  refine ⟨⟨g,hg,v,?_⟩⟩
  intro test htest
  have w : (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∫ x in V,
        P x i j * g i.succ x * partialD j test x) +
      (∫ x in V, inner ℝ (D x) (_root_.gradient test x)) =
      -(∫ x in V, S x * test x) := weak test htest
  have pair := matrix_gradient_pairing_integral V g P
    ((ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hx => mat.symmetry hx)
    ((mat.holder.continuousOn ha).aestronglyMeasurable isOpen_ball.measurableSet) M₀
    ((ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hx => mat.norm _ hx)
    test htest
  change (∫ x in V, inner ℝ (Elliptic.matrixCLM (P x) (vectorOfClasses (fun i => g i.succ) x))
      (_root_.gradient test x)) = -(∫ x in V, (S x - interiorDriftDivergence D x) * test x)
  have mem (w : SpatialPoint → ℝ) (hw : ContinuousOn w C) : MemLp w 2 (volume.restrict V) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall _ _)
      ball_subset_closedBall hw 2
  have h₁ : Integrable (fun x => S x * test x) (volume.restrict V) := (mem _ cont).integrable_mul htest.memLp
  have h₂ : Integrable (fun x => interiorDriftDivergence D x * test x) (volume.restrict V) := (mem _ hdiv).integrable_mul htest.memLp
  simp_rw [sub_mul]
  rw [integral_sub h₁ h₂]
  rw [pair] at w
  have byparts : (∫ x in V, inner ℝ (D x) (_root_.gradient test x)) =
      -(∫ x in V, interiorDriftDivergence D x * test x) := parts test htest
  linarith only [w,byparts]

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
