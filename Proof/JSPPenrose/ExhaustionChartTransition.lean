import JSPPenrose.ExhaustionHessianLimit

/-! Convergence of values and differentials at moving points in arbitrary charts. -/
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

omit [T2Space M] in
theorem transition_regular (c e : SmoothCoordinateChart M) {x : SpatialPoint}
    (hx : x ∈ c.chart.target) (he : c.chart.symm x ∈ e.chart.source) :
    ContDiffAt ℝ 1 (e.chart ∘ c.chart.symm) x := by
  have a := c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hx)
  have b := e.chart_smooth.contMDiffAt (e.chart.open_source.mem_nhds he)
  exact ((b.comp x a).contDiffAt).of_le (by simp)

omit [T2Space M] in
theorem transition_fderiv (c e : SmoothCoordinateChart M) {x : SpatialPoint}
    (hx : x ∈ c.chart.target) (he : c.chart.symm x ∈ e.chart.source) (F : M → ℝ)
    (hf : ContDiffAt ℝ 1 (F ∘ e.chart.symm) (e.chart (c.chart.symm x))) :
    fderiv ℝ (F ∘ c.chart.symm) x =
      (fderiv ℝ (F ∘ e.chart.symm) (e.chart (c.chart.symm x))).comp
        (fderiv ℝ (e.chart ∘ c.chart.symm) x) := by
  have eq : F ∘ c.chart.symm =ᶠ[𝓝 x] (F ∘ e.chart.symm) ∘ (e.chart ∘ c.chart.symm) := by
    filter_upwards [(c.chart.continuousAt_symm hx).preimage_mem_nhds
      (e.chart.open_source.mem_nhds he)] with y hy
    simp only [Function.comp_apply,e.chart.left_inv (show c.chart.symm y ∈ e.chart.source from hy)]
  rw [eq.fderiv_eq]
  exact fderiv_comp x (hf.differentiableAt (by simp))
    ((transition_regular c e hx he).differentiableAt (by simp))

omit [T2Space M] in
theorem JetConvergence.transition (c e : SmoothCoordinateChart M) {F : ℕ → M → ℝ}
    {G : M → ℝ} {R : ℝ} (hf : JetConvergence (fun i => F i ∘ e.chart.symm)
      (G ∘ e.chart.symm) R) {x : SpatialPoint} (hx : x ∈ c.chart.target)
    (he : c.chart.symm x ∈ e.chart.source) (hit : e.chart (c.chart.symm x) ∈ ball 0 R)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {y : ℕ → SpatialPoint}
    (lim : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => (F (φ n) ∘ c.chart.symm) (y n)) atTop (𝓝 ((G ∘ c.chart.symm) x)) ∧
    Tendsto (fun n => fderiv ℝ (F (φ n) ∘ c.chart.symm) (y n)) atTop
      (𝓝 (fderiv ℝ (G ∘ c.chart.symm) x)) := by
  let d := e.chart ∘ c.chart.symm
  let U := ball (0:SpatialPoint) R
  have hs := transition_regular c e hx he
  have a : Tendsto (d ∘ y) atTop (𝓝 (d x)) := hs.continuousAt.tendsto.comp lim
  have ev := a.eventually (isOpen_ball.mem_nhds hit)
  have src := ((c.chart.continuousAt_symm hx).tendsto.comp lim).eventually
    (e.chart.open_source.mem_nhds he)
  have ha : Tendsto (d ∘ y) atTop (𝓝[U] (d x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨a,ev⟩
  have moving {E : Type} [MetricSpace E] {u : ℕ → SpatialPoint → E} {g : SpatialPoint → E}
      (cts : ContinuousOn g U) (h : TendstoUniformlyOn u g atTop U) :
      Tendsto (fun n => u (φ n) (d (y n))) atTop (𝓝 (g (d x))) := by
    have tmp : TendstoUniformlyOn (u ∘ φ) g atTop U :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
        hφ.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)
    exact tmp.tendsto_comp (cts _ hit) ha
  constructor
  · have h := moving hf.regular.continuousOn hf.continuous_limit
    simp only [d,Function.comp_apply,e.chart.left_inv he] at h
    apply h.congr'
    filter_upwards [src] with n hn
    simp only [Function.comp_apply,e.chart.left_inv (show c.chart.symm (y n) ∈ e.chart.source from hn)]
  have df := moving (hf.regular.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl) hf.derivative
  have dd : Tendsto (fun n => fderiv ℝ d (y n)) atTop (𝓝 (fderiv ℝ d x)) :=
    (hs.continuousAt_fderiv (by simp)).tendsto.comp lim
  have comp : Continuous (fun z : (SpatialPoint →L[ℝ] ℝ) × (SpatialPoint →L[ℝ] SpatialPoint) =>
      z.1.comp z.2) := continuous_fst.clm_comp continuous_snd
  rw [transition_fderiv c e hx he G (hf.regular.contDiffAt (isOpen_ball.mem_nhds hit))]
  apply ((comp.tendsto _).comp (df.prodMk_nhds dd)).congr'
  obtain ⟨_,_,_,_,_,_,_,_,reg⟩ := hf.modulus
  filter_upwards [hφ.eventually reg,ev,src,lim.eventually (c.chart.open_target.mem_nhds hx)]
    with n hr hn hn' hc
  exact (transition_fderiv c e hc hn' (F (φ n)) (hr.regular _ (ball_subset_closedBall hn))).symm

end JSPPenrose.FixedProfileJet.ExhaustionData
