import JSPPenrose.ExhaustionFluxPairing
import JSPPenrose.ExhaustionTestPullback

/-! Continuity and locality of the global flux pairing. -/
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

local instance ExhaustionActionRegularMeas : MeasurableSpace M := borel M
local instance ExhaustionActionRegularBorel : BorelSpace M := ⟨rfl⟩
variable {P}

theorem LocalLimit.chartFlux_continuous (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    (k : SpatialIndex) : ContinuousOn (P.chartFlux c G.F G.Z k) c.chart.target :=
  P.continuous_chartFlux c G.F G.Z k Subset.rfl
    (fun _ hx => pullback_regular c hx (k:=1) (G.regular.1 _))
    (fun _ hx => pullback_regular c hx (k:=1) (G.regular.2 _))

theorem LocalLimit.action_continuous (G : P.LocalLimit)
    {φ : M → ℝ} (hφ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ φ) : Continuous (G.action φ) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨c,_,h0,_,src,zero,_⟩ := exists_slope_aligned_normal_chart data
    (fun _ : M => (0:ℝ)) p (P.geom.interior p) mdifferentiableAt_const
  have h : ContinuousAt (G.action φ ∘ c.chart.symm) (c.chart p) := by
    rw [zero]
    have ht := c.chart.open_target.mem_nhds h0
    have a : ContinuousAt (fun x => ∑ k, P.chartFlux c G.F G.Z k x *
        partialDerivative k (φ ∘ c.chart.symm) x) 0 := by
      rw [ContinuousAt]
      apply tendsto_finsetSum
      intro k _
      have hφ' := pullback_regular c h0 (k:=1) ((hφ _).of_le (by simp))
      exact ((G.chartFlux_continuous c k).continuousAt ht).mul
        ((hφ'.fderiv_right (m:=0) (by norm_num)).continuousAt.clm_apply continuousAt_const)
    apply (a.div ((c.volumeDensity_continuousOn data).continuousAt ht)
      (c.volumeDensity_pos data h0).ne').congr_of_eventuallyEq
    filter_upwards [ht] with x hx
    dsimp only [Pi.div_apply]
    rw [← G.action_chart c hx ((hφ _).mdifferentiableAt (by simp)),mul_div_cancel_left₀ _
      (c.volumeDensity_pos data hx).ne']
    rfl
  apply (h.comp (c.chart.continuousAt src)).congr_of_eventuallyEq
  filter_upwards [c.chart.open_source.mem_nhds src] with x hx
  exact congrArg (G.action φ) (c.chart.left_inv hx).symm

theorem LocalLimit.action_const (G : P.LocalLimit) {p : M} {φ : M → ℝ} {a : ℝ}
    (h : φ =ᶠ[𝓝 p] fun _ => a) : G.action φ p = 0 := by
  have eq : data.gradient φ p = 0 := by
    rw [data.gradient_eq_of_eventuallyEq h]
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    unfold SmoothInitialData.gradient
    simp [mvfderiv_const]
  simp [LocalLimit.action,eq]

theorem LocalLimit.action_support (G : P.LocalLimit) (φ : M → ℝ) :
    tsupport (G.action φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_contra hn
  exact hp (G.action_const (notMem_tsupport_iff_eventuallyEq.mp hn))

theorem LocalLimit.integrable_action (G : P.LocalLimit)
    {φ : M → ℝ} (hφ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (G.action φ) data.volume := by
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  exact (G.action_continuous hφ).integrable_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport _) (G.action_support φ))

end JSPPenrose.FixedProfileJet.ExhaustionData
