import JSPPenrose.ExhaustionEndGeometry
import JSPPenrose.CoordinateCurvatureJets
import JSPPenrose.ComponentwiseDecay

/-! Decay of the first two rescaled metric derivatives under only the metric decay on either prepared end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
namespace JSPPenrose.FixedProfileJet.EndBarrier
open CollarCoordinates Matrix Filter Set SmoothCoordinateChart
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem partialEntry_sub_identity (g : TensorField) (d i j : SpatialIndex) :
    partialDerivative d (fun y => (g y - 1) i j) = partialDerivative d (fun y => g y i j) := by
  funext x
  simp only [partialDerivative,Matrix.sub_apply,fderiv_sub_const]

theorem rescaled_metric_jets (e : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (q r : ℝ) (hq : 0 < q) (ht : ∀ y : SpatialPoint, r < ‖y‖ → y ∈ e.chart.target)
    (hdec : TensorDecay 2 q (fun y => e.metricInCoordinates data y - 1)) :
    let g := e.metricInCoordinates data
    Tendsto (fun x => ‖x‖ • (fun i => tensorPartialDerivative i g x)) (cocompact SpatialPoint) (𝓝 0) ∧
    Tendsto (fun x => ‖x‖^2 • (fun i j => tensorPartialDerivative i (tensorPartialDerivative j g) x))
      (cocompact SpatialPoint) (𝓝 0) := by
  intro g
  have sm (x : SpatialPoint) (hx : r < ‖x‖) : ContDiffAt ℝ 2 (fun x => g x - 1) x :=
    ((e.metricInCoordinates_contDiffAt data (ht x hx)).of_le (by norm_num)).sub contDiffAt_const
  obtain ⟨C,hC,R,hR,hbound⟩ := (tensorDecay_iff_coordinatePartial (by decide : 2 ≤ 2) q _ r sm).mp hdec
  have hlim : Tendsto (fun x : SpatialPoint => C*‖x‖^(-q)) (cocompact SpatialPoint) (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop (show 0 < q by linarith)).comp tendsto_norm_cocompact_atTop).const_mul C
  have hlarge : ∀ᶠ x : SpatialPoint in cocompact SpatialPoint, R < ‖x‖ := tendsto_norm_cocompact_atTop.eventually_gt_atTop R
  constructor
  · refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
    filter_upwards [hlarge] with x hx
    have h := hbound 1 (by norm_num) x hx ![i] j k
    change |partialDerivative i (fun y => (g y - 1) j k) x| ≤ _ at h
    rw [partialEntry_sub_identity] at h
    change |‖x‖*partialDerivative i (fun y => g y j k) x| ≤ _
    rw [abs_mul,abs_of_nonneg (norm_nonneg _)]
    convert mul_le_mul_of_nonneg_left h (norm_nonneg x) using 1
    rw [mul_left_comm]
    congr 1
    calc ‖x‖^(-q) = ‖x‖^((1:ℝ) + -(q+↑(1:ℕ))) := by congr 1; norm_num
         _ = _ := by rw [Real.rpow_add (hR.trans hx),Real.rpow_one]

  · refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k =>
      tendsto_pi_nhds.mpr fun l => ?_
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
    filter_upwards [hlarge] with x hx
    have h := hbound 2 (by norm_num) x hx ![i,j] k l
    change |partialDerivative i (partialDerivative j (fun y => (g y - 1) k l)) x| ≤ _ at h
    rw [partialEntry_sub_identity] at h
    change |‖x‖^2 * partialDerivative i (partialDerivative j (fun y => g y k l)) x| ≤ _
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    convert mul_le_mul_of_nonneg_left h (sq_nonneg ‖x‖) using 1
    rw [mul_left_comm]
    congr 1
    calc ‖x‖^(-q) = ‖x‖^((2:ℝ) + -(q+↑(2:ℕ))) := by congr 1; norm_num
         _ = _ := by rw [Real.rpow_add (hR.trans hx),Real.rpow_two]



end JSPPenrose.FixedProfileJet.EndBarrier
