import JSPPenrose.ExhaustionQuadraticSign
import JSPPenrose.ExhaustionDeficit

/-! Intrinsic bulk lower bound, retaining the nonnegative quadratic, forcing and capillary terms. -/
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


open Deformation
variable {P}

theorem LocalLimit.bulk_eq (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {x : SpatialPoint} (hx : x ∈ c.chart.target) :
    let S := G.system c
    let p := c.chart.symm x
    P.bulk G.F G.Z p = S.u x * (P.δ * S.Q x + P.ρ p + P.δ * along S.s S.F x -
      S.loss P.ε P.size (P.weight 4 p) (P.weight (2*P.β) p) P.penalty x) := by
  intro S p
  have h : S.Matches x := G.system_patch hp c hx
  have hd : 0 < c.volumeDensity data x := Real.sqrt_pos.mpr h.patch.positive.det_pos
  apply mul_left_cancel₀ hd.ne'
  have eq := (P.chartBulk_eq c (Subset.rfl : c.chart.target ⊆ c.chart.target)
    G.F G.Z (fun _ _ => G.first_equation.1 _) (fun _ _ => G.regular.2 _)).2 x hx
  rw [← mul_assoc]
  exact eq.symm.trans ((G.system_bulk c hx).trans (h.bulk_eq _ _ _ _ _ _ _))

theorem LocalLimit.bulk_coercive (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : 1 ≤ P.n * P.ε) (c : SmoothCoordinateChart M) {x : SpatialPoint} (hx : x ∈ c.chart.target) :
    let S := G.system c
    let p := c.chart.symm x
    S.u x * (P.δ * S.Q x + P.ρ p + (3*P.δ/4) * along S.s S.F x) -
      P.penaltyError P.n P.ε P.size P.δ P.τ p ≤ P.bulk G.F G.Z p := by
  intro S p
  have h : S.Matches x := G.system_patch hp c hx
  obtain ⟨_,h₀,h₁⟩ := P.weights.2.2.2 p
  have loss := h.penalty_bound P.hδ.1 P.hτ he P.nonneg h₀.1 h₁.1
    (fun t => (P.range t).2) P.off
  rw [G.bulk_eq hp c hx]
  unfold penaltyError
  change _ ≤ S.u x * (P.δ * S.Q x + P.ρ p + P.δ * along S.s S.F x -
      S.loss P.ε P.size (P.weight 4 p) (P.weight (2*P.β) p) P.penalty x)
  change S.u x * _ ≤ _ + deficit P.n P.ε P.size P.δ P.τ _ _ at loss
  linarith only [loss]

theorem LocalLimit.bulk_lower (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : 1 ≤ P.n * P.ε) (p : M) :
    - P.penaltyError P.n P.ε P.size P.δ P.τ p ≤ P.bulk G.F G.Z p := by
  obtain ⟨c,_,h0,back,_,_,_⟩ := exists_slope_aligned_normal_chart data
    (fun _ : M => (0:ℝ)) p (P.geom.interior p) mdifferentiableAt_const
  rw [← back]
  refine le_trans ?_ (G.bulk_coercive hp he c h0)
  rw [le_sub_iff_add_le,neg_add_cancel]
  have h := G.system_patch hp c h0
  have hu : 0 < (G.system c).u 0 := by
    rw [h.weight_eq]
    exact mul_pos (Real.exp_pos _) (mul_pos (profileLapse_pos _ _)
      (WarpedGraph.weight_pos _ _ _ h.patch.positive))
  have hd := P.hδ.1
  exact mul_nonneg hu.le (add_nonneg
    (add_nonneg (mul_nonneg hd.le (G.system_Q_nonneg c h0)) (P.weights.2.2.2 _).1.le)
    (mul_nonneg (by positivity) (h.capillary_nonneg P.hτ.le)))

end JSPPenrose.FixedProfileJet.ExhaustionData
