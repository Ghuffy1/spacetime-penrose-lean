import JSPPenrose.PhysicalSignedDecay

/-! Two-sided decay including the outer faces of the moving cuts and passage to the exhaustion limit. -/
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


theorem cut_second_decay (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    {d : ℝ} (hd : 0 < d) (hd' : d < 1) (hdp : d/2 < P.rate) :
    ∃ B > (0:ℝ), ∃ r > (0:ℝ), ∀ U : P.Solution, ∀ y : SpatialPoint,
      r < ‖y‖ → ‖y‖ ≤ U.r → |U.Z (e.chart.symm y)| ≤ B * radial d y := by
  obtain ⟨B,hB,a,ha,up⟩ := cut_signed_decay hp he hd hd' hdp one_ne_zero
  obtain ⟨C,_,b,_,dn⟩ := cut_signed_decay hp he hd hd' hdp (neg_ne_zero.mpr one_ne_zero)
  obtain ⟨r,_,reg⟩ := P.exterior_region e he
  refine ⟨max B C,lt_max_of_lt_left hB,max a (max b r),lt_max_of_lt_left ha,?_⟩
  intro U y hy hy'
  obtain ⟨lo,h⟩ := max_lt_iff.mp hy
  obtain ⟨low,ht⟩ := max_lt_iff.mp h
  have hp₁ := ha.trans lo
  have hn := (radial_pos d hp₁).le
  rcases hy'.eq_or_lt with eq|lt
  · rw [U.end_zero he (reg y ht).1 eq (hp₁.trans_eq eq),abs_zero]
    exact mul_nonneg (le_max_of_le_left hB.le) hn
  refine abs_le.mpr ⟨?_,?_⟩
  · have v := (dn U y low lt).trans (mul_le_mul_of_nonneg_right (le_max_right B _) hn)
    linarith only [v]
  · simpa only [one_mul] using (up U y lo lt).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ C) hn)

theorem LocalLimit.second_decay (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    {d : ℝ} (hd : 0 < d) (hd' : d < 1) (hdp : d/2 < P.rate) :
    ∃ B > (0:ℝ), ∃ r > (0:ℝ), ∀ y : SpatialPoint,
      r < ‖y‖ → |G.Z (e.chart.symm y)| ≤ B * radial d y := by
  obtain ⟨B,hB,r,hr,bd⟩ := cut_second_decay hp he hd hd' hdp
  refine ⟨B,hB,r,hr,?_⟩
  intro y hy
  apply le_of_tendsto (G.at_point (e.chart.symm y)).2.abs
  filter_upwards [G.escape.eventually (eventually_ge_atTop ‖y‖)] with i hi
  exact bd (G.u i) y hy hi

end JSPPenrose.FixedProfileJet.ExhaustionData
