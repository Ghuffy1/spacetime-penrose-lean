import JSPPenrose.PhysicalEndLimit
import JSPPenrose.ExteriorCurrent

/-! Regularity of the joint energy current in the asymptotic charts of the limiting solution. -/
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


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {u : ℕ → P.Solution} {x : ℕ → SpatialPoint}


theorem LocalLimit.end_state (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (hrate : 1/2 < P.rate) :
    Tendsto (P.endFields e G.F G.Z).state (cocompact SpatialPoint) (𝓝 (flat 0)) := by
  have h := (P.end_conditions e he).2.tendsto_zero P.geom.positive_rate
  have h1 : Tendsto (e.metricInCoordinates data) (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [sub_add_cancel,zero_add] using h.add_const (1:CovariantTensor)
  refine h1.prodMk_nhds (((G.zero_end hp he hrate).1).prodMk_nhds
    (show Tendsto (Exterior.grad (G.F ∘ e.chart.symm)) (cocompact SpatialPoint) (𝓝 0) from ?_))
  obtain ⟨B,_,a,ha,r,_,bound⟩ := G.end_gradient_decay e he
  have lim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha).comp
    (tendsto_norm_cocompact_atTop (E:=SpatialPoint))).const_mul B
  simp only [Function.comp_apply,Real.rpow_zero,one_mul,mul_zero,neg_mul] at lim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  exact (tendsto_norm_cocompact_atTop.eventually_gt_atTop r).mono fun _ h' =>
    (grad_norm _ _).trans (bound _ h')

theorem LocalLimit.current_C1 (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (hrate : 1/2 < P.rate) :
    let U := P.endFields e G.F G.Z
    ∀ᶠ y in cocompact SpatialPoint, ContDiffAt ℝ 1 (P.endParameters.current U) y := by
  intro U
  have hl := G.end_state hp he hrate
  obtain ⟨a,_,_,b⟩ := coefficients_smooth P.n P.positive 0
  filter_upwards [G.end_equations hp he,hl.eventually ((a.of_le (m:=1) (by simp)).eventually (by norm_num)),
    hl.eventually ((b.of_le (m:=1) (by simp)).eventually (by norm_num))] with y h ha hb
  exact current_regular h.1 (ha.comp _ h.1.state_C1) (hb.comp _ h.1.state_C1)

end JSPPenrose.FixedProfileJet.ExhaustionData
