import JSPPenrose.SheetReflection

/-! Transported charts have identical metric coefficients and opposite extrinsic curvature throughout the shared target. -/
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

theorem inverse_eq : R.map.symm = R.map := by
  ext x
  exact R.map.injective ((R.map.apply_symm_apply x).trans (R.twice x).symm)

theorem smooth_inverse : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ R.map.symm :=
  R.inverse_eq.symm ▸ R.smooth

def atlas (e : SmoothCoordinateChart M) : SmoothCoordinateChart M where
  chart := R.map.symm.toOpenPartialHomeomorph.trans e.chart
  chart_smooth := e.chart_smooth.comp R.smooth_inverse.contMDiffOn (fun _ h => h.2)
  inverse_smooth := R.smooth.contMDiffOn.comp (e.inverse_smooth.mono (fun _ h => h.1))
    (t := univ) (fun _ _ => mem_univ _)

theorem atlas_target (e : SmoothCoordinateChart M) : (R.atlas e).chart.target = e.chart.target := by
  ext x
  change (x ∈ e.chart.target ∧ e.chart.symm x ∈ (univ : Set M)) ↔ _
  simp only [mem_univ,and_true]

theorem atlas_source (e : SmoothCoordinateChart M) (x : M) :
    R.map x ∈ (R.atlas e).chart.source ↔ x ∈ e.chart.source := by
  change (R.map x ∈ (univ : Set M) ∧ R.map.symm (R.map x) ∈ e.chart.source) ↔ _
  rw [R.map.symm_apply_apply,and_iff_right (mem_univ _)]

theorem atlas_inverse (e : SmoothCoordinateChart M) (y : SpatialPoint) :
    (R.atlas e).chart.symm y = R.map (e.chart.symm y) := rfl

theorem atlas_differential (e : SmoothCoordinateChart M) {x : SpatialPoint}
    (hx : x ∈ e.chart.target) (v : SpatialPoint) :
    (R.atlas e).inverseDifferential x v =
      mfderiv (𝓡∂ 3) (𝓡∂ 3) R.map (e.chart.symm x) (e.inverseDifferential x v) := by
  have hd := (e.inverse_smooth.contMDiffAt (e.chart.open_target.mem_nhds hx)).mdifferentiableAt
    (by simp)
  exact congrArg (fun L => L v) (mfderiv_comp x ((R.smooth _).mdifferentiableAt (by simp)) hd)

theorem atlas_metric (e : SmoothCoordinateChart M) {x : SpatialPoint} (hx : x ∈ e.chart.target) :
    (R.atlas e).metricInCoordinates data x = e.metricInCoordinates data x := by
  ext i j
  rw [metricInCoordinates,R.atlas_differential e hx,R.atlas_differential e hx]
  exact R.metric _ _ _

theorem atlas_tensor (e : SmoothCoordinateChart M) {x : SpatialPoint} (hx : x ∈ e.chart.target) :
    (R.atlas e).tensorInCoordinates data x = -e.tensorInCoordinates data x := by
  ext i j
  rw [tensorInCoordinates,R.atlas_differential e hx,R.atlas_differential e hx]
  exact R.tensor _ _ _

theorem atlas_tensor_at (e : SmoothCoordinateChart M) (s : ℝ) {x : SpatialPoint}
    (hx : x ∈ e.chart.target) :
    (R.atlas e).tensorInCoordinates (dataAt data s) x =
      -e.tensorInCoordinates (dataAt data s) x := by
  have ht (b : SmoothCoordinateChart M) (i j : SpatialIndex) :
      b.tensorInCoordinates (dataAt data s) x i j =
        tensorFactor s * b.tensorInCoordinates data x i j := by
    change tensorFactor s * b.tensorInCoordinates data x i j + 0 * b.metricInCoordinates data x i j = _
    rw [zero_mul,add_zero]
  ext i j
  rw [Matrix.neg_apply,ht,ht,R.atlas_tensor e hx,Matrix.neg_apply,mul_neg]

end JSPPenrose.FixedProfileJet.SheetReflection
