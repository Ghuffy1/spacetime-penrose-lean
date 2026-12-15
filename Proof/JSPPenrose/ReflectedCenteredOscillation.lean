module
public import JSPPenrose.HalfSpaceWeakQuotient

public import JSPPenrose.ViscousJangReflection
public import JSPPenrose.ReflectedViscousCoefficients
public import JSPPenrose.NeumannWeakGradientAtCenter
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Logic.Function.Conjugate

/-! Centered coefficient and forcing bounds for the actual conormal reflection. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ViscousJangReflection

noncomputable section
set_option maxHeartbeats 1400000

open Filter MeasureTheory Metric Set NeumannReflection
open scoped NNReal Topology RealInnerProductSpace

theorem conjugateCoefficient_eq_of_commute (normal : SpatialIndex)
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint)
    (hcommute : Function.Commute coefficient (reflection normal)) :
    conjugateCoefficient normal coefficient = coefficient := by
  ext vector : 1
  change reflection normal (coefficient (reflection normal vector)) = coefficient vector
  rw [hcommute vector, reflection_involutive]

theorem norm_conjugateCoefficient_le (normal : SpatialIndex)
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) :
    ‖conjugateCoefficient normal coefficient‖ ≤ ‖coefficient‖ := by
  apply (conjugateCoefficient normal coefficient).opNorm_le_bound (norm_nonneg _)
  intro vector
  simpa only [conjugateCoefficient_apply, (reflection normal).norm_map] using
    coefficient.le_opNorm (reflection normal vector)

theorem conjugateCoefficient_difference_bound (normal : SpatialIndex)
    (first second : SpatialPoint →L[ℝ] SpatialPoint) :
    ‖conjugateCoefficient normal first - conjugateCoefficient normal second‖ ≤
      ‖first - second‖ := by
  have hdifference : conjugateCoefficient normal first - conjugateCoefficient normal second =
      conjugateCoefficient normal (first - second) := by
    ext vector : 1
    simp only [ContinuousLinearMap.sub_apply, conjugateCoefficient_apply, map_sub]
  rw [hdifference]
  exact norm_conjugateCoefficient_le normal (first - second)

theorem reflectedCoefficient_centered_oscillation
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (constant exponent : ℝ≥0)
    (hholder : HolderOnWith constant exponent coefficient
      (closedBall base radius ∩ {point | 0 ≤ point normal}))
    (hcommute : Function.Commute (coefficient base) (reflection normal))
    (point : SpatialPoint) (hpoint : point ∈ closedBall base radius) :
    ‖reflectedCoefficient normal coefficient point - coefficient base‖ ≤
      (constant : ℝ) * dist point base ^ (exponent : ℝ) := by
  have hbaseIn : base ∈ closedBall base radius ∩ {point | 0 ≤ point normal} :=
    ⟨mem_closedBall_self hradius, hbase.ge⟩
  by_cases hnonnegative : 0 ≤ point normal
  · simpa only [reflectedCoefficient, if_pos hnonnegative, dist_eq_norm] using
      hholder.dist_le ⟨hpoint, hnonnegative⟩ hbaseIn
  · have hreflection : reflection normal point ∈ closedBall base radius := by
      simpa only [mem_closedBall, reflection_dist_center normal base hbase] using hpoint
    have hupper : 0 ≤ reflection normal point normal := by
      rw [reflection_apply_normal]
      exact neg_nonneg.mpr (le_of_not_ge hnonnegative)
    have hbound := hholder.dist_le ⟨hreflection, hupper⟩ hbaseIn
    rw [reflection_dist_center normal base hbase] at hbound
    have hfixed := conjugateCoefficient_eq_of_commute normal (coefficient base) hcommute
    calc
      _ = ‖conjugateCoefficient normal (coefficient (reflection normal point)) -
          conjugateCoefficient normal (coefficient base)‖ := by
        rw [reflectedCoefficient, if_neg hnonnegative, hfixed]
      _ ≤ ‖coefficient (reflection normal point) - coefficient base‖ :=
        conjugateCoefficient_difference_bound normal _ _
      _ ≤ _ := by simpa only [dist_eq_norm] using hbound

theorem gradientExtension_vector_eq (normal : SpatialIndex)
    (field : SpatialPoint → SpatialPoint) (point : SpatialPoint) :
    WithLp.toLp 2 (fun index =>
      gradientExtension normal (fun index other => field other index) index point) =
      if 0 ≤ point normal then field point else reflection normal (field (reflection normal point)) := by
  by_cases hnonnegative : 0 ≤ point normal
  · ext index
    simp only [PiLp.toLp_apply, gradientExtension,
      signedExtension_of_nonneg normal _ _ hnonnegative, if_pos hnonnegative]
  · ext index
    simp only [PiLp.toLp_apply, gradientExtension,
      signedExtension_of_neg normal _ _ (lt_of_not_ge hnonnegative), if_neg hnonnegative,
      reflection_apply]

theorem gradientExtension_centered_oscillation
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (field : SpatialPoint → SpatialPoint) (constant exponent : ℝ≥0)
    (hholder : HolderOnWith constant exponent field
      (closedBall base radius ∩ {point | 0 ≤ point normal}))
    (hzero : field base normal = 0)
    (point : SpatialPoint) (hpoint : point ∈ closedBall base radius) :
    ‖WithLp.toLp 2 (fun index =>
        gradientExtension normal (fun index other => field other index) index point) - field base‖ ≤
      (constant : ℝ) * dist point base ^ (exponent : ℝ) := by
  have hbaseIn : base ∈ closedBall base radius ∩ {point | 0 ≤ point normal} :=
    ⟨mem_closedBall_self hradius, hbase.ge⟩
  rw [gradientExtension_vector_eq]
  by_cases hnonnegative : 0 ≤ point normal
  · rw [if_pos hnonnegative]
    simpa only [dist_eq_norm] using hholder.dist_le ⟨hpoint, hnonnegative⟩ hbaseIn
  · rw [if_neg hnonnegative]
    have hreflection : reflection normal point ∈ closedBall base radius := by
      simpa only [mem_closedBall, reflection_dist_center normal base hbase] using hpoint
    have hupper : 0 ≤ reflection normal point normal := by
      rw [reflection_apply_normal]
      exact neg_nonneg.mpr (le_of_not_ge hnonnegative)
    have hbound := hholder.dist_le ⟨hreflection, hupper⟩ hbaseIn
    rw [reflection_dist_center normal base hbase] at hbound
    have hfixed := reflection_fix_of_normal_zero normal (field base) hzero
    calc
      _ = ‖reflection normal (field (reflection normal point) - field base)‖ := by
        rw [map_sub, hfixed]
      _ = ‖field (reflection normal point) - field base‖ := (reflection normal).norm_map _
      _ ≤ _ := by simpa only [dist_eq_norm] using hbound

theorem reflected_centered_oscillation_ae
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 < radius)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (field : SpatialPoint → SpatialPoint)
    (coefficientConstant fieldConstant exponent : ℝ≥0)
    (hcoefficient : HolderOnWith coefficientConstant exponent coefficient
      (closedBall base radius ∩ {point | 0 ≤ point normal}))
    (hfield : HolderOnWith fieldConstant exponent field
      (closedBall base radius ∩ {point | 0 ≤ point normal}))
    (hcommute : Function.Commute (coefficient base) (reflection normal))
    (hzero : field base normal = 0)
    (innerRadius : ℝ) (hinner : innerRadius ≤ radius) :
    ∀ᵐ point ∂volume.restrict (ball base innerRadius),
      ‖reflectedCoefficient normal coefficient point - coefficient base‖ ≤
        (coefficientConstant : ℝ) * innerRadius ^ (exponent : ℝ) ∧
      ‖WithLp.toLp 2 (fun index =>
          gradientExtension normal (fun index other => field other index) index point) - field base‖ ≤
        (fieldConstant : ℝ) * innerRadius ^ (exponent : ℝ) := by
  filter_upwards [ae_restrict_mem measurableSet_ball] with point hpoint
  have hclosed : point ∈ closedBall base radius :=
    ball_subset_closedBall ((ball_subset_ball hinner) hpoint)
  have hpower : dist point base ^ (exponent : ℝ) ≤ innerRadius ^ (exponent : ℝ) :=
    Real.rpow_le_rpow dist_nonneg (mem_ball.mp hpoint).le exponent.coe_nonneg
  exact ⟨(reflectedCoefficient_centered_oscillation normal base hbase radius hradius.le
      coefficient coefficientConstant exponent hcoefficient hcommute point hclosed).trans
        (mul_le_mul_of_nonneg_left hpower coefficientConstant.coe_nonneg),
    (gradientExtension_centered_oscillation normal base hbase radius hradius.le
      field fieldConstant exponent hfield hzero point hclosed).trans
        (mul_le_mul_of_nonneg_left hpower fieldConstant.coe_nonneg)⟩

theorem reflectedMatrix_centered_operator_oscillation
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius) (matrix : TensorField)
    (constant exponent : ℝ≥0)
    (hholder : HolderOnWith constant exponent (fun point => Elliptic.matrixCLM (matrix point))
      (closedBall base radius ∩ {point | 0 ≤ point normal}))
    (hcommute : Function.Commute (Elliptic.matrixCLM (matrix base)) (reflection normal))
    (point : SpatialPoint) (hpoint : point ∈ closedBall base radius) :
    ‖Elliptic.matrixCLM (reflectedMatrix normal matrix point) - Elliptic.matrixCLM (matrix base)‖ ≤
      (constant : ℝ) * dist point base ^ (exponent : ℝ) := by
  rw [← reflectedCoefficient_eq_matrix]
  exact reflectedCoefficient_centered_oscillation normal base hbase radius hradius
    (fun point => Elliptic.matrixCLM (matrix point)) constant exponent hholder hcommute point hpoint

theorem reflectedCoefficient_structural_on_closedBall
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (ellipticity bound : ℝ)
    (hstructure : ∀ point ∈ closedBall base radius, 0 ≤ point normal →
      (coefficient point).IsSymmetric ∧
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        inner ℝ (coefficient point vector) vector) ∧ ‖coefficient point‖ ≤ bound)
    (point : SpatialPoint) (hpoint : point ∈ closedBall base radius) :
    (reflectedCoefficient normal coefficient point).IsSymmetric ∧
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        inner ℝ (reflectedCoefficient normal coefficient point vector) vector) ∧
      ‖reflectedCoefficient normal coefficient point‖ ≤ bound := by
  by_cases hnonnegative : 0 ≤ point normal
  · simpa only [reflectedCoefficient, if_pos hnonnegative] using hstructure point hpoint hnonnegative
  · have hreflection : reflection normal point ∈ closedBall base radius := by
      simpa only [mem_closedBall, reflection_dist_center normal base hbase] using hpoint
    have hupper : 0 ≤ reflection normal point normal := by
      rw [reflection_apply_normal]
      exact neg_nonneg.mpr (le_of_not_ge hnonnegative)
    obtain ⟨hsymmetric, hcoercive, hbound⟩ := hstructure _ hreflection hupper
    rw [reflectedCoefficient, if_neg hnonnegative]
    exact ⟨conjugateCoefficient_symmetric normal _ hsymmetric,
      conjugateCoefficient_coercive normal _ ellipticity hcoercive,
      (norm_conjugateCoefficient_le normal _).trans hbound⟩

end

end JSPPenrose.ViscousJangReflection

