import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-! A pair touching the outer edge of a ball chart can be moved to an
overlapping inner chart at strictly smaller coordinate cost. The radial
map is mathlib's smooth inverse of the unit-ball diffeomorphism. -/
noncomputable section
namespace JSPPenrose.ChartComparison
open Metric Set
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def radialFactor (r : ℝ) := (Real.sqrt (1-r^2))⁻¹

private theorem radialFactor_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) :
    radialFactor r ≤ radialFactor s := by
  have hpos : 0 < 1 - s^2 := by nlinarith [sq_nonneg (s-r), mul_pos (sub_pos.mpr hs) (by linarith : 0 < 1+s)]
  have hsqrt : Real.sqrt (1-s^2) ≤ Real.sqrt (1-r^2) :=
    Real.sqrt_le_sqrt (sub_le_sub_left ((sq_le_sq₀ hr (hr.trans hrs)).2 hrs) 1)
  simpa only [radialFactor, one_div] using one_div_le_one_div_of_le (Real.sqrt_pos.2 hpos) hsqrt

/-- The expanded chord is at least the mean of the two endpoint factors
times the original chord. This remains effective when only one point is
near the outer sphere. -/
theorem unitBall_expanded_chord (x y : E) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ((Real.sqrt (1-‖x‖^2))⁻¹ + (Real.sqrt (1-‖y‖^2))⁻¹)/2 * dist x y ≤
      dist (OpenPartialHomeomorph.univUnitBall.symm x) (OpenPartialHomeomorph.univUnitBall.symm y) := by
  let a := radialFactor ‖x‖
  let b := radialFactor ‖y‖
  have ordered : 0 ≤ (a-b)*(‖x‖^2-‖y‖^2) := by
    rcases le_total ‖x‖ ‖y‖ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (radialFactor_mono (norm_nonneg _) h hy))
        (sub_nonpos.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h))
    · exact mul_nonneg (sub_nonneg.mpr (radialFactor_mono (norm_nonneg _) h hx))
        (sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h))
  have hinner : (a+b)/2*‖x-y‖^2 ≤ inner ℝ (a • x-b • y) (x-y) := by
    rw [norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x y]
    linarith only [ordered]
  rw [OpenPartialHomeomorph.univUnitBall_symm_apply, OpenPartialHomeomorph.univUnitBall_symm_apply,
    dist_eq_norm, dist_eq_norm]
  change (a+b)/2*‖x-y‖ ≤ ‖a • x-b • y‖
  by_cases hxy : x=y
  · simp [hxy, a, b]
  · have hn : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    apply (mul_le_mul_iff_left₀ hn).mp
    calc
      (a+b)/2 * ‖x-y‖ * ‖x-y‖ = (a+b)/2*‖x-y‖^2 := by ring
      _ ≤ inner ℝ (a • x-b • y) (x-y) := hinner
      _ ≤ _ := real_inner_le_norm _ _

theorem unitBall_dist_le_expanded (x y : E) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    dist x y ≤ dist (OpenPartialHomeomorph.univUnitBall.symm x)
      (OpenPartialHomeomorph.univUnitBall.symm y) := by
  have one (z : E) (hz : ‖z‖ < 1) : 1 ≤ (Real.sqrt (1-‖z‖^2))⁻¹ := by
    simpa [radialFactor] using radialFactor_mono (r := 0) (by norm_num) (norm_nonneg z) hz
  have average : 1 ≤ ((Real.sqrt (1-‖x‖^2))⁻¹ + (Real.sqrt (1-‖y‖^2))⁻¹)/2 := by
    linarith [one x hx,one y hy]
  exact (le_mul_of_one_le_left dist_nonneg average).trans (unitBall_expanded_chord x y hx hy)

/-- The radius depends only on the comparison slope of the inner charts.
It works for any boundary endpoint and every distinct point of the larger patch. -/
theorem exists_unitBall_edge_expansion (L : ℝ) :
    ∃ r ∈ Ioo (1/2 : ℝ) 1, ∀ (x y : E), ‖x‖=r → ‖y‖≤r → x≠y →
      L*dist x y < dist (OpenPartialHomeomorph.univUnitBall.symm x)
        (OpenPartialHomeomorph.univUnitBall.symm y) := by
  let c : ℝ := 1 / (4*(|L|+1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hsmall : c ≤ 1/4 := by
    dsimp [c]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [abs_nonneg L]
  let r := Real.sqrt (1-c^2)
  have hr2 : r^2 = 1-c^2 := Real.sq_sqrt (by nlinarith [sq_le_sq₀ hc.le (by norm_num : 0 ≤ (1/4:ℝ)) |>.2 hsmall])
  have hlow : 1/2 < r := by nlinarith [Real.sqrt_nonneg (1-c^2), sq_le_sq₀ hc.le (by norm_num : 0 ≤ (1/4:ℝ)) |>.2 hsmall]
  have hhigh : r < 1 := by nlinarith [Real.sqrt_nonneg (1-c^2), sq_pos_of_pos hc]
  refine ⟨r,⟨hlow,hhigh⟩,?_⟩
  intro x y hx hy hxy
  have gain := unitBall_expanded_chord x y (hx.trans_lt hhigh) (hy.trans_lt hhigh)
  have root : Real.sqrt (1-‖x‖^2) = c := by rw [hx,hr2]; simpa using Real.sqrt_sq hc.le
  rw [root] at gain
  have hinv : c⁻¹ = 4*(|L|+1) := by simp [c]
  rw [hinv] at gain
  apply lt_of_lt_of_le _ gain
  apply mul_lt_mul_of_pos_right _ (dist_pos.mpr hxy)
  have nonneg : 0 ≤ (Real.sqrt (1-‖y‖^2))⁻¹ := by positivity
  linarith [le_abs_self L, abs_nonneg L]

end JSPPenrose.ChartComparison
#print axioms JSPPenrose.ChartComparison.unitBall_expanded_chord
#print axioms JSPPenrose.ChartComparison.exists_unitBall_edge_expansion
