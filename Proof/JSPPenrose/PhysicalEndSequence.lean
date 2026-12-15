import JSPPenrose.PhysicalEndEquations
import JSPPenrose.ExteriorPowers
import JSPPenrose.ExhaustionIntegrableWeights
import JSPPenrose.ExhaustionFirstGradientDecay

/-! Control of the first field and the two source weights along arbitrary sequences in moving end annuli. -/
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


theorem solution_escape (hx : Tendsto x atTop (cocompact SpatialPoint))
    (hu : ∀ i, ‖x i‖ < (u i).r) :
    Tendsto (fun i => (u i).r) atTop atTop :=
  tendsto_atTop_mono (fun i => (hu i).le) (tendsto_norm_cocompact_atTop.comp hx)

theorem end_first_small (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    (hx : Tendsto x atTop (cocompact SpatialPoint)) (hu : ∀ i, ‖x i‖ < (u i).r) (a : ℝ) :
    Tendsto (fun i => (radial a (x i))⁻¹ * (u i).F (e.chart.symm (x i))) atTop (𝓝 0) := by
  obtain ⟨C,_,d,hd,r,_,L,bd⟩ := P.cut_decay e he
  simp only [inv_radial]
  apply faster_than_power (f:=fun i => (u i).F (e.chart.symm (x i))) (C:=C) hx hd
  filter_upwards [(solution_escape hx hu).eventually (eventually_ge_atTop L),
    (tendsto_norm_cocompact_atTop.comp hx).eventually_gt_atTop r,
    hx.eventually (P.end_conditions e he).1] with i h₁ h₂ ht
  rw [Real.norm_eq_abs,← (u i).end_agrees e he ht (hu i).le]
  exact bd _ h₁ _ h₂

theorem end_grad_exp (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    (hx : Tendsto x atTop (cocompact SpatialPoint)) (hu : ∀ i, ‖x i‖ < (u i).r) :
    ∃ C : ℝ, ∃ d > (0:ℝ), ∀ᶠ i in atTop,
      ‖Exterior.grad ((u i).F ∘ e.chart.symm) (x i)‖ ≤ C * Real.exp (-(d*‖x i‖)) := by
  obtain ⟨C,_,d,hd,r,_,L,bd⟩ := P.cut_gradient_decay e he
  refine ⟨C,d,hd,?_⟩
  filter_upwards [(solution_escape hx hu).eventually (eventually_ge_atTop L),
    (tendsto_norm_cocompact_atTop.comp hx).eventually_gt_atTop r] with i h₁ h₂
  exact (grad_norm _ _).trans (bd _ h₁ _ h₂ (hu i))

omit [T2Space M] in
theorem end_weight_small (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    (hx : Tendsto x atTop (cocompact SpatialPoint)) {a : ℝ} (ha : a < 2) :
    Tendsto (fun i => P.weight 4 (e.chart.symm (x i)) / (radial a (x i))^2) atTop (𝓝 0) ∧
    Tendsto (fun i => P.weight (2*P.β) (e.chart.symm (x i))) atTop (𝓝 0) := by
  obtain ⟨R,bd⟩ := P.end_weights e he
  have ev := (tendsto_norm_cocompact_atTop.comp hx).eventually_gt_atTop R
  constructor
  · exact weight_lower_order ha hx (ev.mono fun i h =>
      ⟨(P.weights.2.2.2 _).2.1.1,(bd _ h).1⟩)
  · have lim := (radial_zero (mul_pos (by norm_num : (0:ℝ)<2) P.hβ)).comp hx
    apply squeeze_zero' (Eventually.of_forall fun i => (P.weights.2.2.2 _).2.2.1) _ lim
    filter_upwards [ev] with i h
    simpa only [Function.comp_apply,radial,neg_mul] using (bd (x i) h).2

end JSPPenrose.FixedProfileJet.ExhaustionData
