import JSPPenrose.EndScaledJets
import JSPPenrose.EndRicciContinuity

/-! Decay of the rescaled Ricci entries under only the metric decay on either prepared end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
namespace JSPPenrose.FixedProfileJet.EndBarrier
open CollarCoordinates Matrix Filter Set SmoothCoordinateChart
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
theorem rescaled_ricci (e : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (q r : ℝ) (hq : 0 < q) (ht : ∀ y : SpatialPoint, r < ‖y‖ → y ∈ e.chart.target)
    (hdec : TensorDecay 2 q (fun y => e.metricInCoordinates data y - 1)) :
    Tendsto (fun x => ‖x‖^2 • coordinateRicci (e.metricInCoordinates data) x)
      (cocompact SpatialPoint) (𝓝 0) := by
  let g := e.metricInCoordinates data
  let F := fun x i => tensorPartialDerivative i g x
  let S := fun x i j => tensorPartialDerivative i (tensorPartialDerivative j g) x
  let m₀ := ((1 : CovariantTensor),(0 : SpatialIndex → CovariantTensor),(0 : SpatialIndex → SpatialIndex → CovariantTensor))
  obtain ⟨hF,hS⟩ := rescaled_metric_jets e data q r hq ht hdec
  have h1 : Tendsto g (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [sub_add_cancel,zero_add] using (hdec.tendsto_zero hq).add_const (1:CovariantTensor)
  have hpar := h1.prodMk_nhds (hF.prodMk_nhds hS)
  have hlarge : ∀ᶠ x : SpatialPoint in cocompact SpatialPoint, r < ‖x‖ :=
    tendsto_norm_cocompact_atTop.eventually_gt_atTop r
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  let J := fun m : CovariantTensor × (SpatialIndex → CovariantTensor) × (SpatialIndex → SpatialIndex → CovariantTensor) =>
    metricRicciJet m.1 m.2.1 m.2.2 i j
  have hcont : ContinuousAt J m₀ := ricci_cont_at_flat i j

  have h := hcont.tendsto.comp hpar
  have hz : J m₀ = 0 := by simp [J,m₀,metricRicciJet,metricChristoffelJet,metricChristoffelDerivativeJet]
  rw [hz] at h
  apply h.congr'
  filter_upwards [hlarge] with x hx
  have htar := ht x hx
  change metricRicciJet (g x) (‖x‖ • F x) (‖x‖^2 • S x) i j = ‖x‖^2 * coordinateRicci g x i j
  rw [scaled_ricci]
  apply congrArg (fun u : ℝ => ‖x‖^2 * u)
  unfold metricRicciJet coordinateRicci
  simp_rw [partialDerivative_coordinateChristoffel (metric:=g) (e.metricInCoordinates_contDiffAt data htar)
    (e.metricInCoordinates_posDef data htar).det_pos.ne']
  rfl

end JSPPenrose.FixedProfileJet.EndBarrier
