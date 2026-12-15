import JSPPenrose.PhysicalNewtonDecay
import JSPPenrose.ExhaustionEndHeightGap

/-! Critical decay of the implicit height and disappearance of the penalty at infinity. -/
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


theorem height_from_gap {C d B y z : ℝ} {a : SpatialPoint}
    (hc : 0 < C) (hd : 0 < d) (ha : 0 < ‖a‖)
    (hz : |z| ≤ B * radial 1 a) (h : z - y ∈ Icc (0:ℝ) (C * Real.exp (-(d*‖a‖)))) :
    |y| ≤ (B+C/d) * radial 1 a := by
  have h1 : Real.exp (-(d*‖a‖)) ≤ d⁻¹ * radial 1 a := by
    rw [radial,Real.rpow_neg ha.le,Real.rpow_one,Real.exp_neg,← mul_inv]
    exact inv_anti₀ (mul_pos hd ha)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have h2 := h.2.trans (mul_le_mul_of_nonneg_left h1 hc.le)
  have hl := h.1
  rw [add_mul,div_eq_mul_inv,mul_assoc C]
  exact abs_le.mpr ⟨by linarith only [h2,(abs_le.mp hz).1],
    by linarith only [hl,(abs_le.mp hz).2,h2]⟩

theorem cut_height_inverse (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (hrate : 1/2 < P.rate) :
    ∃ A > (0:ℝ), ∃ r > (0:ℝ), ∀ U : P.Solution, ∀ y : SpatialPoint,
      r < ‖y‖ → ‖y‖ ≤ U.r →
      |truncationHeight data (P.cut U.r) U.F U.Z P.n P.positive (e.chart.symm y)| ≤ A * radial 1 y := by
  obtain ⟨B,hB,r,hr,bd⟩ := cut_inverse_decay hp he hrate
  obtain ⟨C,hC,d,hd,r₁,_,L,gap⟩ := P.end_cut_height_gap e he
  refine ⟨B+C/d,by positivity,max r (max r₁ L),lt_max_of_lt_left hr,?_⟩
  intro U y hy hu
  obtain ⟨h₀,h'⟩ := max_lt_iff.mp hy
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h'
  exact height_from_gap hC hd (hr.trans h₀) (bd U y h₀ hu)
    (gap U (h₂.le.trans hu) y h₁ hu)

theorem LocalLimit.height_inverse (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (hrate : 1/2 < P.rate) :
    ∃ A > (0:ℝ), ∃ r > (0:ℝ), ∀ y : SpatialPoint, r < ‖y‖ →
      |P.height G.F G.Z (e.chart.symm y)| ≤ A * radial 1 y := by
  obtain ⟨B,hB,r,hr,bd⟩ := G.inverse_decay hp he hrate
  obtain ⟨C,hC,d,hd,r₁,_,gap⟩ := G.end_height_gap e he
  refine ⟨B+C/d,by positivity,max r r₁,lt_max_of_lt_left hr,?_⟩
  intro y hy
  obtain ⟨h₀,h₁⟩ := max_lt_iff.mp hy
  exact height_from_gap hC hd (hr.trans h₀) (bd y h₀) (gap y h₁)

theorem zero_of_power (f : SpatialPoint → ℝ) {A r : ℝ}
    (h : ∀ y, r < ‖y‖ → |f y| ≤ A * radial 1 y) :
    Tendsto f (cocompact SpatialPoint) (𝓝 0) := by
  have h₀ := (radial_zero zero_lt_one).const_mul A
  rw [mul_zero] at h₀
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₀
  exact (tendsto_norm_cocompact_atTop.eventually_gt_atTop r).mono fun _ h' => h _ h'

theorem LocalLimit.zero_end (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (hrate : 1/2 < P.rate) :
    Tendsto (G.Z ∘ e.chart.symm) (cocompact SpatialPoint) (𝓝 0) ∧
    Tendsto (P.hChart e G.F G.Z) (cocompact SpatialPoint) (𝓝 0) := by
  obtain ⟨_,_,_,_,h₁⟩ := G.inverse_decay hp he hrate
  obtain ⟨_,_,_,_,h₂⟩ := G.height_inverse hp he hrate
  exact ⟨zero_of_power _ h₁,zero_of_power _ h₂⟩

theorem LocalLimit.no_penalty_end (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (hrate : 1/2 < P.rate)
    (hn : 1 < P.n * P.ε) :
    ∀ᶠ y in cocompact SpatialPoint, P.penalty (P.n * (P.hChart e G.F G.Z y + P.ε)) = 0 := by
  have h := (((G.zero_end hp he hrate).2.add_const P.ε).const_mul P.n)
  rw [zero_add] at h
  exact (h.eventually (Ici_mem_nhds hn)).mono fun _ h' => P.off _ h'

end JSPPenrose.FixedProfileJet.ExhaustionData
