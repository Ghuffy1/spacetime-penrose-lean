import JSPPenrose.ResponsePointFormula
import JSPPenrose.HessianPointLimit

/-! Pointwise passage to the physical scalar source along jets with vanishing coordinate Hessian error. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponsePointLimitMeas : MeasurableSpace M := borel M
local instance ResponsePointLimitBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open IntrinsicFixedProfileSecondMap CompactFlatHessian
open scoped Matrix.Norms.Elementwise
variable [ConnectedSpace M]

theorem scalar_state_coordinates (e : SmoothCoordinateChart M) (i : ℝ × A.Input)
    {x : SpatialPoint} (ht : x ∈ e.chart.target) (hi : e.chart.symm x ∈ interior A.cut) :
    A.scalarState e i (e.chart.symm x) =
      (A.chartPrescription e i x, (_root_.gradient (A.chartPrescription e i) x).ofLp,
        (_root_.gradient (A.chartScalar e i) x).ofLp,
        coordinateHessian (e.metricInCoordinates data) (A.chartScalar e i) x) := by
  have hm := mem_interior_iff_mem_nhds.mp hi
  have hz := (i.2.val.regular.contMDiffAt hm).mdifferentiableAt one_ne_zero
  have hu := (A.solve_spec i.1 (A.decode i.2)).regular.contMDiffAt hm
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact e.coordinate_frame_first_covector _ ht hz
  · exact e.coordinate_frame_first_covector _ ht (hu.mdifferentiableAt (by norm_num))
  · funext k l
    exact e.hessianTensor_eq_coordinates_of_contMDiffAt_two (dataAt data i.1) _ k l ht hu

theorem scalar_state_tendsto (e : SmoothCoordinateChart M) {x : SpatialPoint}
    (ht : x ∈ e.chart.target) (hi : e.chart.symm x ∈ interior A.cut)
    {i : ℝ × A.Input} {s : ℕ → ℝ × A.Input} (hs : Tendsto s atTop (𝓝 i))
    (hd : Tendsto (fun n => A.hessianError e i (s n) x) atTop (𝓝 0)) :
    Tendsto (fun n => A.scalarState e (s n) (e.chart.symm x)) atTop
      (𝓝 (A.scalarState e i (e.chart.symm x))) := by
  have hu := A.continuous_jet_at_fixed_point e ht hi _ A.continuous_scalar
  have hz := A.continuous_jet_at_fixed_point e ht hi (fun j => j.2.val)
    (continuous_subtype_val.comp continuous_snd)
  have z : Continuous (fun j => (_root_.gradient (A.chartPrescription e j) x).ofLp) := by
    apply continuous_pi
    intro k
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hz.snd
  have u : Continuous (fun j => (_root_.gradient (A.chartScalar e j) x).ofLp) := by
    apply continuous_pi
    intro k
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hu.snd
  have v : Continuous (fun j => A.chartPrescription e j x) := hz.fst
  simp_rw [A.scalar_state_coordinates e _ ht hi]
  exact ((v.tendsto i).comp hs).prodMk_nhds (((z.tendsto i).comp hs).prodMk_nhds
    (((u.tendsto i).comp hs).prodMk_nhds (A.coordinate_hessian_tendsto e ht hi hs hd)))

theorem scalar_source_tendsto (e : SmoothCoordinateChart M) {x : SpatialPoint}
    (ht : x ∈ e.chart.target) (hi : e.chart.symm x ∈ interior A.cut)
    {i : ℝ × A.Input} {s : ℕ → ℝ × A.Input} (hs : Tendsto s atTop (𝓝 i))
    (hd : Tendsto (fun n => A.hessianError e i (s n) x) atTop (𝓝 0)) :
    Tendsto (fun n => A.responseSource (s n).1 (s n).2 (e.chart.symm x)) atTop
      (𝓝 (A.responseSource i.1 i.2 (e.chart.symm x))) := by
  let p := e.chart.symm x
  have hj := ((continuous_fst.tendsto i).comp hs).prodMk_nhds (A.scalar_state_tendsto e ht hi hs hd)
  have h := ((A.continuous_loadOnJet e p).tendsto _).comp hj
  rw [A.scalar_state_formula e i (e.chart.map_target ht) hi]
  exact h.congr' (Eventually.of_forall fun n => (A.scalar_state_formula e (s n) (e.chart.map_target ht) hi).symm)

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
