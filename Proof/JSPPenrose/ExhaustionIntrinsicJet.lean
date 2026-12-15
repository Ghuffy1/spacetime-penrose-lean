import JSPPenrose.ExhaustionJetLimit

/-! First derivatives in a smooth chart determine convergence of the intrinsic gradients at its center. -/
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


omit [T2Space M] in
theorem jet_intrinsic (d : SmoothInitialData M)
    {c : SmoothCoordinateChart M} {x : M} (hx : x ∈ c.chart.source) {R : ℝ} (hit : c.chart x ∈ ball 0 R)
    {F : ℕ → M → ℝ} {f : M → ℝ}
    (h : JetConvergence (fun i => F i ∘ c.chart.symm) (f ∘ c.chart.symm) R) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 f x ∧
    Tendsto (fun i => d.gradient (F i) x) atTop (𝓝 (d.gradient f x)) ∧
    Tendsto (fun i => d.tangentNorm x (d.gradient (F i) x)) atTop
      (𝓝 (d.tangentNorm x (d.gradient f x))) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨d.metric.toRiemannianMetric⟩
  have near (w : M → ℝ) : w =ᶠ[𝓝 x] (w ∘ c.chart.symm) ∘ c.chart := by
    filter_upwards [c.chart.open_source.mem_nhds hx] with y hy
    simp only [Function.comp_apply,c.chart.left_inv hy]
  have chart := (c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds hx)).of_le
    (by norm_num : (1:ℕ∞ω) ≤ (⊤:ℕ∞))
  have reg := h.regular.contDiffAt (isOpen_ball.mem_nhds hit)
  refine ⟨(reg.contMDiffAt.comp x chart).congr_of_eventuallyEq (near f),?_⟩
  let L := (NormedSpace.fromTangentSpace (c.chart x)).toContinuousLinearMap.comp
    (mfderiv (𝓡∂ 3) 𝓘(ℝ,SpatialPoint) c.chart x)
  let T := fun a : SpatialPoint →L[ℝ] ℝ =>
    (InnerProductSpace.toDual ℝ (SpatialTangent x)).symm (a.comp L)
  have cont : Continuous T := (InnerProductSpace.toDual ℝ (SpatialTangent x)).symm.continuous.comp
    (continuous_id.clm_comp continuous_const)
  have eq (w : M → ℝ) (hw : ContDiffAt ℝ 1 (w ∘ c.chart.symm) (c.chart x)) :
      T (fderiv ℝ (w ∘ c.chart.symm) (c.chart x)) = d.gradient w x := by
    have e : mvfderiv (I := 𝓡∂ 3) w x =
        mvfderiv (I := 𝓡∂ 3) ((w ∘ c.chart.symm) ∘ c.chart) x := by
      unfold mvfderiv
      rw [(near w).mfderiv_eq]
      rfl
    unfold SmoothInitialData.gradient
    rw [e,mvfderiv_comp x (hw.contMDiffAt.mdifferentiableAt one_ne_zero)
      (chart.mdifferentiableAt one_ne_zero),mvfderiv_eq_fderiv]
    rfl
  obtain ⟨_,_,_,_,_,_,_,_,bd⟩ := h.modulus
  have lim := (cont.tendsto _).comp (h.derivative.tendsto_at hit)
  rw [eq f reg] at lim
  have grad : Tendsto (fun i => d.gradient (F i) x) atTop (𝓝 (d.gradient f x)) :=
    lim.congr' (bd.mono fun i hi => eq _ (hi.regular _ (ball_subset_closedBall hit)))
  exact ⟨grad,by simpa only [d.tangentNorm_eq_bundle_norm] using grad.norm⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
