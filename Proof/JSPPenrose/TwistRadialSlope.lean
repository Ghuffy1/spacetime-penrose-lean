import JSPPenrose.TwistRadial

/-! Sharp radial scaling for the outer derivative applied to a vector field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000



open scoped Develop.Instances
open AsymptoticEnd
variable {e : AsymptoticEnd X} {L : ℝ} {y : SpatialPoint} {p : X}

variable {ℓ : Develop.Dual SpatialPoint}

lemma radial_differential (hs : x ∈ e.chart.source) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) (testAt e L) x v =
      -(deriv (rise L) ‖e.chart x‖ *
        fderiv ℝ (fun y : SpatialPoint => ‖y‖) (e.chart x)
          (push e.toSmoothCoordinateChart x v)) := by
  let F (y : SpatialPoint) := ‖y‖
  let G (t : ℝ) := 1 - rise L t
  have he : testAt e L =ᶠ[𝓝 x] (G ∘ F) ∘ e.chart := by
    filter_upwards [on_source (L := L) hs] with y hy
    rw [testAt,hy]; rfl
  have hp := e.chart.map_source hs
  rw [e.chart_target] at hp
  have hn : e.chart x ≠ 0 := norm_pos_iff.mp (e.radius_pos.trans hp)
  have hF : DifferentiableAt ℝ F (e.chart x) := (contDiffAt_norm ℝ hn (n := ∞)).differentiableAt
    (by simp)
  have hG := (((rise_smooth L).differentiable (by simp) ‖e.chart x‖).hasDerivAt.const_sub 1)
  have hg : HasDerivAt G (-deriv (rise L) ‖e.chart x‖) (F (e.chart x)) := hG
  have h := hg.differentiableAt.comp (e.chart x) hF
  rw [mvfderiv_eq_of_eventuallyEq he,mvfderiv_comp_apply x h.mdifferentiableAt
    ((e.chart_smooth.contMDiffAt (e.chart.open_source.mem_nhds hs)).mdifferentiableAt (by simp)),
    mvfderiv_eq_fderiv]
  change fderiv ℝ (G ∘ F) (e.chart x) (push e.toSmoothCoordinateChart x v) = _
  rw [fderiv_comp _ hg.differentiableAt hF,comp_apply,
    fderiv_eq_smul_deriv,hg.deriv,smul_eq_mul,mul_neg,mul_comm]

theorem radial_slope : ∃ B : ℝ, 0 < B ∧ ∀ (L : ℝ), 0 < L → ∀ x ∈ e.chart.source,
    ∀ v : SpatialTangent x,
      ‖e.chart x‖ * |mvfderiv (I := 𝓡∂ 3) (testAt e L) x v| ≤
        B * ‖push e.toSmoothCoordinateChart x v‖ := by
  obtain ⟨B,hB,h⟩ := deriv_bound
  refine ⟨B,hB,?_⟩
  intro L hL x hx v
  have hb := h L hL ‖e.chart x‖
  rw [abs_mul,abs_norm] at hb
  let F := fderiv ℝ (fun y : SpatialPoint => ‖y‖) (e.chart x)
  have h1 : ‖F‖ ≤ 1 := by
    simpa only [NNReal.coe_one] using (norm_fderiv_le_of_lipschitz ℝ
      (x₀ := e.chart x) (C := 1) (f := fun y : SpatialPoint => ‖y‖) lipschitzWith_one_norm)
  rw [radial_differential hx,abs_neg,abs_mul,← mul_assoc]
  apply mul_le_mul hb _ (abs_nonneg _) hB.le
  rw [← Real.norm_eq_abs]
  exact (F.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) h1)

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
