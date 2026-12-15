module

public import JSPPenrose.NeumannWeakGradientAtCenter
public import Mathlib.Topology.MetricSpace.Holder

/-!
Holder estimates on a closed upper half-ball extend across its flat face.
Odd reflection uses the vanishing face value and a factor of two.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Metric Set
open scoped Topology NNReal ENNReal

namespace JSPPenrose.NeumannReflection

variable {dimension : ℕ}

private theorem holderOnWith_of_abs_bound
    {X : Type*} [PseudoMetricSpace X] {region : Set X} {function : X → ℝ}
    {constant exponent : ℝ≥0}
    (hbound : ∀ first ∈ region, ∀ second ∈ region,
      |function first - function second| ≤ (constant : ℝ) * dist first second ^ (exponent : ℝ)) :
    HolderOnWith constant exponent function region := by
  intro first hfirst second hsecond
  calc
    edist (function first) (function second) = ENNReal.ofReal |function first - function second| := by
      rw [edist_dist, dist_eq_norm, Real.norm_eq_abs]
    _ ≤ ENNReal.ofReal ((constant : ℝ) * dist first second ^ (exponent : ℝ)) :=
      ENNReal.ofReal_le_ofReal (hbound first hfirst second hsecond)
    _ = (constant : ℝ≥0∞) * edist first second ^ (exponent : ℝ) := by
      rw [ENNReal.ofReal_mul constant.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg exponent.coe_nonneg]

theorem normalProjection_dist_center_le (normal : Fin dimension)
    (base point : CoordinateSpace dimension) (hbase : base normal = 0) :
    dist (normalProjection normal point) base ≤ dist point base := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro index _
  by_cases hindex : index = normal
  · subst index
    simp only [PiLp.sub_apply, normalProjection_apply_normal, hbase, sub_self, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _
  · simp [normalProjection, PiLp.sub_apply, hindex]

theorem evenExtension_holderOn_closedBall (normal : Fin dimension)
    (base : CoordinateSpace dimension) (hbase : base normal = 0) (radius : ℝ)
    {function : CoordinateSpace dimension → ℝ} {constant exponent : ℝ≥0}
    (hholder : HolderOnWith constant exponent function
      (closedBall base radius ∩ {point | 0 ≤ point normal})) :
    HolderOnWith constant exponent (evenExtension normal function) (closedBall base radius) := by
  have hfoldDistance (point : CoordinateSpace dimension) :
      dist (foldUpper normal point) base = dist point base := by
    by_cases hpoint : 0 ≤ point normal
    · simp only [foldUpper, if_pos hpoint]
    · simp only [foldUpper, if_neg hpoint]
      exact reflection_dist_center normal base hbase point
  apply holderOnWith_of_abs_bound
  intro first hfirst second hsecond
  have hfirstFold : foldUpper normal first ∈ closedBall base radius ∩ {point | 0 ≤ point normal} :=
    ⟨by simpa only [mem_closedBall, hfoldDistance] using hfirst, foldUpper_nonneg normal first⟩
  have hsecondFold : foldUpper normal second ∈ closedBall base radius ∩ {point | 0 ≤ point normal} :=
    ⟨by simpa only [mem_closedBall, hfoldDistance] using hsecond, foldUpper_nonneg normal second⟩
  have hbound := hholder.dist_le hfirstFold hsecondFold
  simp only [dist_eq_norm, Real.norm_eq_abs] at hbound
  simp only [evenExtension_eq_comp_fold, Function.comp_apply]
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (norm_foldUpper_sub_le normal first second)
      exponent.coe_nonneg) constant.coe_nonneg)

theorem oddExtension_holderOn_closedBall (normal : Fin dimension)
    (base : CoordinateSpace dimension) (hbase : base normal = 0) (radius : ℝ)
    {function : CoordinateSpace dimension → ℝ} {constant exponent : ℝ≥0}
    (hholder : HolderOnWith constant exponent function
      (closedBall base radius ∩ {point | 0 ≤ point normal}))
    (hinterface : ∀ point ∈ closedBall base radius, point normal = 0 → function point = 0) :
    HolderOnWith (2 * constant) exponent (signedExtension normal (-1) function)
      (closedBall base radius) := by
  have hfaceBound (point : CoordinateSpace dimension)
      (hpoint : point ∈ closedBall base radius) (hupper : 0 ≤ point normal) :
      |function point| ≤ (constant : ℝ) * |point normal| ^ (exponent : ℝ) := by
    have hprojection : normalProjection normal point ∈ closedBall base radius :=
      (normalProjection_dist_center_le normal base point hbase).trans hpoint
    have hzero := normalProjection_apply_normal normal point
    have hbound := hholder.dist_le ⟨hpoint, hupper⟩ ⟨hprojection, hzero.ge⟩
    simpa only [hinterface _ hprojection hzero, dist_eq_norm, Real.norm_eq_abs,
      sub_zero, norm_sub_normalProjection] using hbound
  have hcross (upper lower : CoordinateSpace dimension)
      (hupperBall : upper ∈ closedBall base radius) (hlowerBall : lower ∈ closedBall base radius)
      (hupper : 0 ≤ upper normal) (hlower : lower normal < 0) :
      |signedExtension normal (-1) function upper - signedExtension normal (-1) function lower| ≤
        (2 * (constant : ℝ)) * ‖upper - lower‖ ^ (exponent : ℝ) := by
    have hreflectionBall : reflection normal lower ∈ closedBall base radius := by
      simpa only [mem_closedBall, reflection_dist_center normal base hbase] using hlowerBall
    have hreflection : 0 ≤ (reflection normal lower) normal := by
      rw [reflection_apply_normal]
      exact neg_nonneg.mpr hlower.le
    have hcoordinate : upper normal - lower normal ≤ ‖upper - lower‖ := by
      have h := PiLp.norm_apply_le (upper - lower) normal
      simpa only [PiLp.sub_apply, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (hlower.le.trans hupper))] using h
    have hupperCoordinate : |upper normal| ≤ ‖upper - lower‖ := by
      rw [abs_of_nonneg hupper]
      have hsub : upper normal ≤ upper normal - lower normal := by linarith
      exact hsub.trans hcoordinate
    have hlowerCoordinate : |(reflection normal lower) normal| ≤ ‖upper - lower‖ := by
      rw [reflection_apply_normal, abs_neg, abs_of_neg hlower]
      have hsum : -lower normal ≤ upper normal - lower normal := by linarith
      exact hsum.trans hcoordinate
    have hupperBound := (hfaceBound upper hupperBall hupper).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hupperCoordinate exponent.coe_nonneg) constant.coe_nonneg)
    have hlowerBound := (hfaceBound (reflection normal lower) hreflectionBall hreflection).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hlowerCoordinate exponent.coe_nonneg) constant.coe_nonneg)
    rw [signedExtension_of_nonneg normal (-1) function hupper,
      signedExtension_of_neg normal (-1) function hlower, neg_one_mul, sub_neg_eq_add]
    calc
      |function upper + function (reflection normal lower)| ≤
          |function upper| + |function (reflection normal lower)| := abs_add_le _ _
      _ ≤ (constant : ℝ) * ‖upper - lower‖ ^ (exponent : ℝ) +
          (constant : ℝ) * ‖upper - lower‖ ^ (exponent : ℝ) := add_le_add hupperBound hlowerBound
      _ = (2 * (constant : ℝ)) * ‖upper - lower‖ ^ (exponent : ℝ) := by ring
  apply holderOnWith_of_abs_bound
  intro first hfirstBall second hsecondBall
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, dist_eq_norm]
  have hdouble : (constant : ℝ) * ‖first - second‖ ^ (exponent : ℝ) ≤
      (2 * (constant : ℝ)) * ‖first - second‖ ^ (exponent : ℝ) := by
    nlinarith [mul_nonneg constant.coe_nonneg (Real.rpow_nonneg (norm_nonneg (first - second)) (exponent : ℝ))]
  by_cases hfirst : 0 ≤ first normal
  · by_cases hsecond : 0 ≤ second normal
    · have hbound := hholder.dist_le ⟨hfirstBall, hfirst⟩ ⟨hsecondBall, hsecond⟩
      simp only [dist_eq_norm, Real.norm_eq_abs] at hbound
      simpa only [signedExtension_of_nonneg normal (-1) function hfirst,
        signedExtension_of_nonneg normal (-1) function hsecond] using hbound.trans hdouble
    · exact hcross first second hfirstBall hsecondBall hfirst (lt_of_not_ge hsecond)
  · by_cases hsecond : 0 ≤ second normal
    · have hbound := hcross second first hsecondBall hfirstBall hsecond (lt_of_not_ge hfirst)
      simpa only [abs_sub_comm, norm_sub_rev] using hbound
    · have hfirstNegative := lt_of_not_ge hfirst
      have hsecondNegative := lt_of_not_ge hsecond
      have hfirstReflected : reflection normal first ∈ closedBall base radius := by
        simpa only [mem_closedBall, reflection_dist_center normal base hbase] using hfirstBall
      have hsecondReflected : reflection normal second ∈ closedBall base radius := by
        simpa only [mem_closedBall, reflection_dist_center normal base hbase] using hsecondBall
      have hfirstUpper : 0 ≤ (reflection normal first) normal := by
        rw [reflection_apply_normal]
        exact neg_nonneg.mpr hfirstNegative.le
      have hsecondUpper : 0 ≤ (reflection normal second) normal := by
        rw [reflection_apply_normal]
        exact neg_nonneg.mpr hsecondNegative.le
      have hbound := hholder.dist_le ⟨hfirstReflected, hfirstUpper⟩ ⟨hsecondReflected, hsecondUpper⟩
      have hnorm : ‖reflection normal first - reflection normal second‖ = ‖first - second‖ := by
        rw [← map_sub, (reflection normal).norm_map]
      simp only [dist_eq_norm, Real.norm_eq_abs, hnorm] at hbound
      simpa only [signedExtension_of_neg normal (-1) function hfirstNegative,
        signedExtension_of_neg normal (-1) function hsecondNegative, neg_one_mul,
        neg_sub_neg, abs_sub_comm] using hbound.trans hdouble

end JSPPenrose.NeumannReflection
