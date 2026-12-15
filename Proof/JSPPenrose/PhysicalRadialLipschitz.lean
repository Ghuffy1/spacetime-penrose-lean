import JSPPenrose.ExhaustionFluxCutoff
import JSPPenrose.ExhaustionSlopeMetric

/-! An outer radial taper of unit thickness has uniformly bounded Euclidean slope on every sphere. -/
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


open FluxCutoff

theorem uniform_taper :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ R : ℝ, LipschitzWith K (fun x : SpatialPoint => taper R 1 ‖x‖) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=0+1)).exists_bound_of_continuousOn
    (kernel_continuous 0 1).continuousOn
  let K : ℝ≥0 := ⟨max C 1,le_max_of_le_right zero_le_one⟩
  have hk : 0 < K := NNReal.coe_pos.mp (lt_max_of_lt_right zero_lt_one)
  have ht : LipschitzWith K (taper 0 1) := by
    apply lipschitzWith_of_nnNorm_deriv_le ((taper_smooth 0 1).differentiable (by simp))
    intro x
    have h : ‖kernel 0 1 x‖ ≤ (K:ℝ) := by
      by_cases hx : x ∈ Icc (0:ℝ) (0+1)
      · exact (hC x hx).trans (le_max_left _ _)
      rw [kernel_out zero_lt_one hx,norm_zero]
      exact K.coe_nonneg
    rw [kernel,norm_neg] at h
    exact NNReal.coe_le_coe.mp h
  refine ⟨K,hk,fun R => ?_⟩
  have hs : LipschitzWith 1 (fun x : SpatialPoint => ‖x‖ - R) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [dist_eq_norm] using (dist_norm_norm_le x y)
  simpa only [Function.comp_def,taper,sub_zero,mul_one] using ht.comp hs

omit [T2Space M] in
theorem gradient_zero_near {f : M → ℝ} {p : M} {v : ℝ}
    (h : f =ᶠ[𝓝 p] (fun _ => v)) : data.gradient f p = 0 := by
  rw [data.gradient_eq_zero_iff]
  unfold mvfderiv
  rw [h.mfderiv_eq]
  exact mvfderiv_const v


omit [T2Space M] in
theorem cutoff_slope_end (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) {K : ℝ≥0}
    (hk : ∀ R : ℝ, LipschitzWith K (fun x : SpatialPoint => taper R 1 ‖x‖)) :
    ∀ᶠ R : ℝ in atTop, ∀ p ∈ e.chart.source,
      data.tangentNorm p (data.gradient (P.radialCutoff R 1) p) ≤ 2 * (K:ℝ) := by
  obtain ⟨r,hr,bound⟩ := P.physical_slope_far e he
  filter_upwards [eventually_gt_atTop r,eventually_ge_atTop P.baseRadius] with R hR hR'
  intro p hp
  by_cases h : ‖e.chart p‖ < R
  · have ht : P.radialCutoff R 1 =ᶠ[𝓝 p] (fun _ => (1:ℝ)) := by
      have hh := (e.chart.continuousAt hp).norm.eventually (gt_mem_nhds h)
      filter_upwards [hh,e.chart.open_source.mem_nhds hp] with q hq hq'
      rw [P.cutoff_on e he _ _ hq', taper_inner zero_lt_one (le_of_lt hq)]
    rw [gradient_zero_near ht,data.tangentNorm_zero]
    positivity
  let x := e.chart p
  have hx : x ∈ e.chart.target := e.chart.map_source hp
  have hl : (P.radialCutoff R 1 ∘ e.chart.symm) =ᶠ[𝓝 x]
      (fun z : SpatialPoint => taper R 1 ‖z‖) := by
    filter_upwards [e.chart.open_target.mem_nhds hx] with y hy
    rw [Function.comp_apply,P.cutoff_on e he _ _ (e.chart.map_target hy),e.chart.right_inv hy]
  have a := (bound x (hR.trans_le (le_of_not_gt h))).2 _
    ((P.cutoff_smooth hR' zero_lt_one).mdifferentiable (by simp) _)
  rw [hl.fderiv_eq,show e.chart.symm x = p from e.chart.left_inv hp] at a
  exact a.trans (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ (hk R)) (by norm_num))

end JSPPenrose.FixedProfileJet.ExhaustionData
