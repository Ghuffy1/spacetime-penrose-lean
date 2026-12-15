import JSPPenrose.ExhaustionShellBound

/-! The amplitude divided by the local interior radius is exponentially small even when that radius tends to zero at the moving face. -/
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


open EndBarrier

def patch (σ R : ℝ) (x : SpatialPoint) := min σ ((R-‖x‖)/4)

theorem patch_pos {σ R : ℝ} {x : SpatialPoint} (hs : 0 < σ) (hx : ‖x‖ < R) :
    0 < patch σ R x := lt_min hs (div_pos (sub_pos.mpr hx) (by norm_num))

theorem patch_inside {σ R : ℝ} {x : SpatialPoint} (hs : σ ≤ 1/6) (hx : ‖x‖ < R)
    {y : SpatialPoint} (hy : y ∈ closedBall x (2 * patch σ R x)) :
    ‖x‖ - 1 < ‖y‖ ∧ ‖y‖ < R := by
  have h := mem_closedBall.mp hy
  rw [dist_eq_norm] at h
  have z := abs_le.mp (abs_norm_sub_norm_le y x)
  have a : patch σ R x ≤ σ := min_le_left _ _
  have b : patch σ R x ≤ (R-‖x‖)/4 := min_le_right _ _
  constructor
  · linarith only [h,a,hs,z.1]
  · linarith only [h,b,hx,z.2]

theorem scaled_values (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M)))
    {σ : ℝ} (hs : 0 < σ) (hs' : σ ≤ 1/6) :
    ∃ A > (0:ℝ), ∃ d > (0:ℝ), ∃ r > (0:ℝ), ∃ L : ℝ,
      ∀ u : P.Solution, L ≤ u.r → ∀ x : SpatialPoint, r < ‖x‖ → ‖x‖ < u.r →
      let s := patch σ u.r x
      ∀ y ∈ closedBall x (s/2), |u.F (e.chart.symm y)| ≤ A*s*Real.exp (-(d*‖x‖)) := by
  obtain ⟨B,hB,b,hb,r,hr,L,bd⟩ := P.cut_decay e he
  obtain ⟨C,hC,c,hc,L',sh⟩ := P.end_shell e he
  obtain ⟨r',_,ext⟩ := P.exterior_region e he
  let d := min b c
  have hd : 0 < d := lt_min hb hc
  let A := max (B*Real.exp d/σ) (C*5)
  have hA : 0 < A := (show 0 < C * 5 by positivity).trans_le (le_max_right _ _)
  refine ⟨A,hA,d,hd,max r r'+1,by linarith only [hr,le_max_left r r'],max L L',?_⟩
  intro u hu x hx hxr s y hy
  have hp : 0 < s := patch_pos hs hxr
  have yy := patch_inside hs' hxr
    (closedBall_subset_closedBall (show s/2 ≤ 2*s by linarith) hy)
  have yb : max r r' < ‖y‖ := by linarith only [yy.1,hx]
  have ht := (ext y ((le_max_right ..).trans_lt yb)).1
  rw [← u.end_agrees e he ht yy.2.le]
  change _ ≤ A*s*Real.exp (-(d*‖x‖))
  rcases le_total σ ((u.r-‖x‖)/4) with small | large
  · have eq : s = σ := min_eq_left small
    have a : B * Real.exp d ≤ A * s := by
      rw [eq]
      exact (div_le_iff₀ hs).mp (le_max_left _ _)
    refine (bd u ((le_max_left _ _).trans hu) y ((le_max_left ..).trans_lt yb)).trans ?_
    calc
      _ ≤ B * Real.exp (d + -(d*‖x‖)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hB.le
        linarith only [mul_le_mul_of_nonneg_right (show d ≤ b from min_le_left _ _) (norm_nonneg y),
          mul_lt_mul_of_pos_left yy.1 hd]
      _ = B * Real.exp d * Real.exp (-(d*‖x‖)) := by rw [Real.exp_add,← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right a (Real.exp_pos _).le
  have eq : s = (u.r-‖x‖)/4 := min_eq_right large
  have hsmall : s ≤ 1/6 := (show s ≤ σ from min_le_left _ _).trans hs'
  have gap : u.r - ‖y‖ ≤ 5*s := by
    have h := mem_closedBall.mp hy
    rw [dist_eq_norm] at h
    linarith only [eq,h,(abs_le.mp (abs_norm_sub_norm_le y x)).1,hp]
  have hysh : y ∈ shell u.r := ⟨by linarith only [gap,hsmall],yy.2.le⟩
  have ev : Real.exp (-(c*u.r)) ≤ Real.exp (-(d*‖x‖)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul (min_le_right _ _) hxr.le (norm_nonneg _) hc.le))
  calc
    _ ≤ C * Real.exp (-(c*u.r)) * (u.r - ‖y‖) := sh u ((le_max_right _ _).trans hu) y hysh
    _ ≤ C * Real.exp (-(d*‖x‖)) * (5*s) := mul_le_mul (mul_le_mul_of_nonneg_left ev hC.le)
      gap (sub_nonneg.mpr yy.2.le) (by positivity)
    _ = C*5*s*Real.exp (-(d*‖x‖)) := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end JSPPenrose.FixedProfileJet.ExhaustionData
