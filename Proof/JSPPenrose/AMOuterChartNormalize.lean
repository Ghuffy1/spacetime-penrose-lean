import JSPPenrose.ShearedInteriorChart
import JSPPenrose.CoordinateLaplacian
import JSPPenrose.LocalCoordinateTensorRegularity

/-! Orthonormal spatial charts at arbitrary interior points. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Chart
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M} {x : SpatialPoint}

theorem chart_at_coordinate (D : SmoothInitialData M)
    (hx : x ∈ c.chart.target) :
    ∃ (a : SmoothCoordinateChart M) (z : SpatialPoint),
      z ∈ a.chart.target ∧ a.chart.symm z = c.chart.symm x ∧ a.metricInCoordinates D z = 1 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  have hn : Module.finrank ℝ (SpatialTangent (c.chart.symm x)) = 3 := by
    rw [← (c.inverseDifferentialEquiv hx).finrank_eq]
    exact finrank_euclideanSpace_fin
  let b : OrthonormalBasis SpatialIndex ℝ (SpatialTangent (c.chart.symm x)) :=
    (stdOrthonormalBasis ℝ (SpatialTangent (c.chart.symm x))).reindex (finCongr hn)
  let L : SpatialPoint ≃L[ℝ] SpatialPoint :=
    (b.repr.symm.toLinearEquiv.trans (c.inverseDifferentialEquiv hx).symm).toContinuousLinearEquiv
  let g := L.toHomeomorph.toOpenPartialHomeomorph
  have h1 : ContDiffOn ℝ ∞ g g.source := L.contDiff.contDiffOn
  have h2 : ContDiffOn ℝ ∞ g.symm g.target := L.symm.contDiff.contDiffOn
  let a := c.changeCoordinates g h1 h2
  let z := L.symm x
  have hzx : g z = x := L.apply_symm_apply _
  have hz : z ∈ a.chart.target := ⟨mem_univ _, show g z ∈ c.chart.target by rw [hzx]; exact hx⟩
  have he : a.chart.symm z = c.chart.symm x := congrArg c.chart.symm hzx
  refine ⟨a,z,hz,he,?_⟩
  have hd : fderiv ℝ g z = L.toContinuousLinearMap := L.hasFDerivAt.fderiv
  have hL (i : SpatialIndex) :
      c.inverseDifferential x (L (spatialDirection i)) = b.repr.symm (spatialDirection i) :=
    (c.inverseDifferentialEquiv hx).apply_symm_apply _
  ext i j
  unfold a SmoothCoordinateChart.metricInCoordinates
  rw [c.changeCoordinates_inverseDifferential g h1 h2 hz, hd]
  change D.metric.inner (c.chart.symm (g z))
      (c.inverseDifferential (g z) (L (spatialDirection i)))
      (c.inverseDifferential (g z) (L (spatialDirection j))) = _
  rw [hzx, hL, hL]
  change inner ℝ (b.repr.symm (spatialDirection i))
    (b.repr.symm (spatialDirection j)) = _
  rw [b.repr.symm.inner_map_map]
  simp [spatialDirection, Matrix.one_apply, EuclideanSpace.inner_single_left]

theorem chart_at_point (D : SmoothInitialData M) (hp : (𝓡∂ 3).IsInteriorPoint p) :
    ∃ (a : SmoothCoordinateChart M) (z : SpatialPoint),
      z ∈ a.chart.target ∧ a.chart.symm z = p ∧ a.metricInCoordinates D z = 1 := by
  let c := interiorSmoothCoordinateChart p
  have hx : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hp
  obtain ⟨a,z,hz,he,hm⟩ := chart_at_coordinate D (c.chart.map_source hx)
  exact ⟨a,z,hz,he.trans (c.chart.left_inv hx),hm⟩

end JSPPenrose.AMOuter.Chart
