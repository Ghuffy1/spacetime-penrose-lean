module

public import JSPPenrose.AsymptoticUniformMetricBounds
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
First derivatives of the coordinate connection use the inverse-metric
first derivative and the metric second derivative. These pointwise
estimates require no third derivatives of the asymptotic metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter
open scoped Topology ContDiff Manifold BigOperators RealInnerProductSpace Matrix.Norms.Elementwise

theorem norm_fderiv_tensorEntry_le {field : TensorField} {point : SpatialPoint}
    (hfield : DifferentiableAt ℝ field point) (row column : SpatialIndex) :
    ‖fderiv ℝ (fun other => field other row column) point‖ ≤ ‖fderiv ℝ field point‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro vector
  rw [fderiv_apply (differentiableAt_pi.mp hfield row) column, fderiv_apply hfield row]
  change ‖(fderiv ℝ field point vector) row column‖ ≤ ‖fderiv ℝ field point‖ * ‖vector‖
  exact (Matrix.norm_apply_le_norm (fderiv ℝ field point vector) (i := row) (j := column)).trans
    ((fderiv ℝ field point).le_opNorm vector)

theorem norm_fderiv_partialDerivative_le {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfunction : ContDiffAt ℝ 2 function point) (index : SpatialIndex) :
    ‖fderiv ℝ (partialDerivative index function) point‖ ≤
      ‖fderiv ℝ (fderiv ℝ function) point‖ := by
  have hdiff := (hfunction.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold partialDerivative
  rw [fderiv_clm_apply hdiff (differentiableAt_const _)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
  have hnorm := (fderiv ℝ (fderiv ℝ function) point).flip.le_opNorm (spatialDirection index)
  simpa [spatialDirection, ContinuousLinearMap.opNorm_flip] using hnorm

theorem norm_fderiv_partialDerivative_tensorEntry_le {field : TensorField} {point : SpatialPoint}
    (hfield : ContDiffAt ℝ 2 field point) (index row column : SpatialIndex) :
    ‖fderiv ℝ (partialDerivative index (fun other => field other row column)) point‖ ≤
      ‖fderiv ℝ (fderiv ℝ field) point‖ := by
  have hentry : ContDiffAt ℝ 2 (fun other => field other row column) point :=
    (tensorEntryMap row column).contDiff.contDiffAt.comp point hfield
  apply (norm_fderiv_partialDerivative_le hentry index).trans
  apply ContinuousLinearMap.opNorm_le_bound
    (fderiv ℝ (fderiv ℝ (fun other => field other row column)) point)
    (norm_nonneg (fderiv ℝ (fderiv ℝ field) point))
  intro first
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro second
  have hequal :
      fderiv ℝ (fderiv ℝ (fun other => field other row column)) point first second =
        (fderiv ℝ (fderiv ℝ field) point first second) row column := by
    have hiter := iteratedFDeriv_tensorEntry hfield 2 (by norm_num) ![first, second] row column
    simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] using hiter
  rw [hequal]
  exact (Matrix.norm_apply_le_norm (fderiv ℝ (fderiv ℝ field) point first second)
    (i := row) (j := column)).trans
    (((fderiv ℝ (fderiv ℝ field) point first).le_opNorm second).trans
      (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ field) point).le_opNorm first)
        (norm_nonneg _)))

theorem norm_fderiv_scalar_mul_le {first second : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfirst : DifferentiableAt ℝ first point) (hsecond : DifferentiableAt ℝ second point) :
    ‖fderiv ℝ (fun other => first other * second other) point‖ ≤
      ‖first point‖ * ‖fderiv ℝ second point‖ +
        ‖second point‖ * ‖fderiv ℝ first point‖ := by
  rw [fderiv_fun_mul hfirst hsecond]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])

theorem norm_fderiv_coordinateChristoffel_le {metric : TensorField} {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : (metric point).det ≠ 0)
    (a i j : SpatialIndex) :
    ‖fderiv ℝ (fun other => coordinateChristoffel metric other a i j) point‖ ≤
      (9 / 2 : ℝ) * (‖(metric point)⁻¹‖ * ‖fderiv ℝ (fderiv ℝ metric) point‖ +
        ‖fderiv ℝ metric point‖ * ‖fderiv ℝ (fun other => (metric other)⁻¹) point‖) := by
  let bracket := fun l other => partialDerivative i (fun x => metric x l j) other +
    partialDerivative j (fun x => metric x i l) other -
    partialDerivative l (fun x => metric x i j) other
  have hmetricDiff := hmetric.differentiableAt (by simp)
  have hinverse := contDiffAt_tensor_inverse hmetric hdet
  have hentry (row column : SpatialIndex) := (tensorEntryMap row column).contDiff.contDiffAt.comp point hmetric
  have hinverseEntry (row column : SpatialIndex) :=
    (tensorEntryMap row column).contDiff.contDiffAt.comp point hinverse
  have hpartial (index row column : SpatialIndex) :
      ContDiffAt ℝ ∞ (partialDerivative index (fun other => metric other row column)) point :=
    ((hentry row column).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hbracketDiff (l : SpatialIndex) : DifferentiableAt ℝ (bracket l) point :=
    (((hpartial i l j).add (hpartial j i l)).sub (hpartial l i j)).differentiableAt (by simp)
  have hbracketValue (l : SpatialIndex) : ‖bracket l point‖ ≤ 3 * ‖fderiv ℝ metric point‖ := by
    calc
      _ ≤ (‖partialDerivative i (fun x => metric x l j) point‖ +
          ‖partialDerivative j (fun x => metric x i l) point‖) +
          ‖partialDerivative l (fun x => metric x i j) point‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (‖fderiv ℝ metric point‖ + ‖fderiv ℝ metric point‖) + ‖fderiv ℝ metric point‖ := by
        gcongr <;> exact norm_partialDerivative_tensorEntry_le hmetricDiff _ _ _
      _ = _ := by ring
  have hbracketDerivative (l : SpatialIndex) :
      ‖fderiv ℝ (bracket l) point‖ ≤ 3 * ‖fderiv ℝ (fderiv ℝ metric) point‖ := by
    have hderivative : HasFDerivAt (bracket l)
        (fderiv ℝ (partialDerivative i (fun x => metric x l j)) point +
          fderiv ℝ (partialDerivative j (fun x => metric x i l)) point -
          fderiv ℝ (partialDerivative l (fun x => metric x i j)) point) point :=
      (((hpartial i l j).differentiableAt (by simp)).hasFDerivAt.add
        ((hpartial j i l).differentiableAt (by simp)).hasFDerivAt).sub
          ((hpartial l i j).differentiableAt (by simp)).hasFDerivAt
    rw [hderivative.fderiv]
    calc
      _ ≤ (‖fderiv ℝ (partialDerivative i (fun x => metric x l j)) point‖ +
          ‖fderiv ℝ (partialDerivative j (fun x => metric x i l)) point‖) +
          ‖fderiv ℝ (partialDerivative l (fun x => metric x i j)) point‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (‖fderiv ℝ (fderiv ℝ metric) point‖ + ‖fderiv ℝ (fderiv ℝ metric) point‖) +
          ‖fderiv ℝ (fderiv ℝ metric) point‖ := by
        gcongr <;> exact norm_fderiv_partialDerivative_tensorEntry_le (hmetric.of_le (by simp)) _ _ _
      _ = _ := by ring
  have htermDiff (l : SpatialIndex) :
      DifferentiableAt ℝ (fun other => (metric other)⁻¹ a l * bracket l other) point :=
    ((hinverseEntry a l).differentiableAt (by simp)).mul (hbracketDiff l)
  have hterm (l : SpatialIndex) :
      ‖fderiv ℝ (fun other => (metric other)⁻¹ a l * bracket l other) point‖ ≤
        3 * (‖(metric point)⁻¹‖ * ‖fderiv ℝ (fderiv ℝ metric) point‖ +
          ‖fderiv ℝ metric point‖ * ‖fderiv ℝ (fun other => (metric other)⁻¹) point‖) := by
    calc
      _ ≤ ‖(metric point)⁻¹ a l‖ * ‖fderiv ℝ (bracket l) point‖ +
          ‖bracket l point‖ * ‖fderiv ℝ (fun other => (metric other)⁻¹ a l) point‖ :=
        norm_fderiv_scalar_mul_le ((hinverseEntry a l).differentiableAt (by simp)) (hbracketDiff l)
      _ ≤ ‖(metric point)⁻¹‖ * (3 * ‖fderiv ℝ (fderiv ℝ metric) point‖) +
          (3 * ‖fderiv ℝ metric point‖) * ‖fderiv ℝ (fun other => (metric other)⁻¹) point‖ := by
        gcongr
        · exact Matrix.norm_apply_le_norm _
        · exact hbracketDerivative l
        · exact hbracketValue l
        · exact norm_fderiv_tensorEntry_le (hinverse.differentiableAt (by simp)) a l
      _ = _ := by ring
  have hconnection : (fun other => coordinateChristoffel metric other a i j) =
      (fun other => (1 / 2 : ℝ) • (∑ l, (metric other)⁻¹ a l * bracket l other)) := by
    funext other
    simp only [coordinateChristoffel, bracket, smul_eq_mul]
    ring
  have hsumDerivative : HasFDerivAt
      (fun other => ∑ l, (metric other)⁻¹ a l * bracket l other)
      (∑ l, fderiv ℝ (fun other => (metric other)⁻¹ a l * bracket l other) point) point :=
    HasFDerivAt.fun_sum (fun l _ => (htermDiff l).hasFDerivAt)
  have hconnectionDerivative : HasFDerivAt
      (fun other => coordinateChristoffel metric other a i j)
      ((1 / 2 : ℝ) • ∑ l, fderiv ℝ (fun other => (metric other)⁻¹ a l * bracket l other) point) point := by
    rw [hconnection]
    exact hsumDerivative.const_smul (1 / 2 : ℝ)
  rw [hconnectionDerivative.fderiv, norm_smul]
  norm_num only [Real.norm_eq_abs, abs_of_pos (show 0 < (1 / 2 : ℝ) by norm_num)]
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ _l : SpatialIndex,
        3 * (‖(metric point)⁻¹‖ * ‖fderiv ℝ (fderiv ℝ metric) point‖ +
          ‖fderiv ℝ metric point‖ * ‖fderiv ℝ (fun other => (metric other)⁻¹) point‖) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact norm_sum_le_of_le Finset.univ (fun l _ => hterm l)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

def coordinateDriftLift : CartesianPoint →L[ℝ] SpatialPoint :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : SpatialIndex => ℝ)).symm.toContinuousLinearMap

theorem coordinateLaplacianDrift_eq_lift (metric : TensorField) (point : SpatialPoint) :
    coordinateLaplacianDrift metric point = coordinateDriftLift
      (fun a => ∑ i, ∑ j, (metric point)⁻¹ i j * coordinateChristoffel metric point a i j) := rfl

theorem norm_coordinateLaplacianDrift_le {metric : TensorField} {point : SpatialPoint}
    {connectionBound : ℝ} (hconnectionBound : 0 ≤ connectionBound)
    (hconnection : ∀ a i j, ‖coordinateChristoffel metric point a i j‖ ≤ connectionBound) :
    ‖coordinateLaplacianDrift metric point‖ ≤
      ‖coordinateDriftLift‖ * (9 * ‖(metric point)⁻¹‖ * connectionBound) := by
  rw [coordinateLaplacianDrift_eq_lift]
  apply (coordinateDriftLift.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  calc
    _ ≤ ∑ _i : SpatialIndex, ∑ _j : SpatialIndex, ‖(metric point)⁻¹‖ * connectionBound := by
      apply norm_sum_le_of_le
      intro i _
      apply norm_sum_le_of_le
      intro j _
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_apply_le_norm _) (hconnection a i j)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem norm_fderiv_coordinateLaplacianDrift_le {metric : TensorField} {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : (metric point).det ≠ 0)
    {connectionBound connectionDerivativeBound : ℝ}
    (hconnectionBound : 0 ≤ connectionBound)
    (hconnectionDerivativeBound : 0 ≤ connectionDerivativeBound)
    (hconnection : ∀ a i j, ‖coordinateChristoffel metric point a i j‖ ≤ connectionBound)
    (hconnectionDerivative : ∀ a i j,
      ‖fderiv ℝ (fun other => coordinateChristoffel metric other a i j) point‖ ≤ connectionDerivativeBound) :
    ‖fderiv ℝ (coordinateLaplacianDrift metric) point‖ ≤
      ‖coordinateDriftLift‖ * (9 *
        (‖(metric point)⁻¹‖ * connectionDerivativeBound +
          connectionBound * ‖fderiv ℝ (fun other => (metric other)⁻¹) point‖)) := by
  let component := fun a other => ∑ i, ∑ j,
    (metric other)⁻¹ i j * coordinateChristoffel metric other a i j
  have hinverse := contDiffAt_tensor_inverse hmetric hdet
  have htermDiff (a i j : SpatialIndex) : DifferentiableAt ℝ
      (fun other => (metric other)⁻¹ i j * coordinateChristoffel metric other a i j) point :=
    (((tensorEntryMap i j).contDiff.contDiffAt.comp point hinverse).differentiableAt (by simp)).mul
      ((contDiffAt_coordinateChristoffel hmetric hdet a i j).differentiableAt (by simp))
  have hcomponentDiff (a : SpatialIndex) : DifferentiableAt ℝ (component a) point :=
    DifferentiableAt.fun_sum (fun i _ => DifferentiableAt.fun_sum (fun j _ => htermDiff a i j))
  have hterm (a i j : SpatialIndex) :
      ‖fderiv ℝ (fun other => (metric other)⁻¹ i j * coordinateChristoffel metric other a i j) point‖ ≤
        ‖(metric point)⁻¹‖ * connectionDerivativeBound +
          connectionBound * ‖fderiv ℝ (fun other => (metric other)⁻¹) point‖ := by
    apply (norm_fderiv_scalar_mul_le
      (((tensorEntryMap i j).contDiff.contDiffAt.comp point hinverse).differentiableAt (by simp))
      ((contDiffAt_coordinateChristoffel hmetric hdet a i j).differentiableAt (by simp))).trans
    gcongr
    · change ‖(metric point)⁻¹ i j‖ ≤ ‖(metric point)⁻¹‖
      exact Matrix.norm_apply_le_norm ((metric point)⁻¹) (i := i) (j := j)
    · exact hconnectionDerivative a i j
    · exact hconnection a i j
    · exact norm_fderiv_tensorEntry_le (hinverse.differentiableAt (by simp)) i j
  have hcomponent (a : SpatialIndex) : ‖fderiv ℝ (component a) point‖ ≤
      9 * (‖(metric point)⁻¹‖ * connectionDerivativeBound +
        connectionBound * ‖fderiv ℝ (fun other => (metric other)⁻¹) point‖) := by
    have hcomponentDerivative : HasFDerivAt (component a)
        (∑ i, ∑ j, fderiv ℝ
          (fun other => (metric other)⁻¹ i j * coordinateChristoffel metric other a i j) point) point :=
      HasFDerivAt.fun_sum (fun i _ => HasFDerivAt.fun_sum (fun j _ => (htermDiff a i j).hasFDerivAt))
    rw [hcomponentDerivative.fderiv]
    calc
      _ ≤ ∑ _i : SpatialIndex, ∑ _j : SpatialIndex,
          (‖(metric point)⁻¹‖ * connectionDerivativeBound +
            connectionBound * ‖fderiv ℝ (fun other => (metric other)⁻¹) point‖) := by
        apply norm_sum_le_of_le
        intro i _
        exact norm_sum_le_of_le Finset.univ (fun j _ => hterm a i j)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hidentity : coordinateLaplacianDrift metric =
      coordinateDriftLift ∘ (fun other a => component a other) := rfl
  rw [hidentity, fderiv_comp point coordinateDriftLift.differentiableAt
    (differentiableAt_pi.mpr hcomponentDiff), coordinateDriftLift.fderiv, fderiv_pi hcomponentDiff]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  exact mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.norm_pi_le_of_le hcomponent (by positivity)) (norm_nonneg _)

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_connection_derivative_decay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ rate > (1 / 2 : ℝ), ∃ constant > (0 : ℝ), ∃ radius ≥ (1 : ℝ),
      endChart.radius ≤ radius ∧ ∀ point : SpatialPoint, radius < ‖point‖ →
        ‖(endChart.metricInCoordinates data point)⁻¹‖ ≤ 2 ∧
        ‖fderiv ℝ (fun other => (endChart.metricInCoordinates data other)⁻¹) point‖ ≤
          constant * ‖point‖ ^ (-(rate + 1)) ∧
        ∀ a i j : SpatialIndex,
          ‖coordinateChristoffel (endChart.metricInCoordinates data) point a i j‖ ≤
            constant * ‖point‖ ^ (-(rate + 1)) ∧
          ‖fderiv ℝ (fun other => coordinateChristoffel (endChart.metricInCoordinates data) other a i j) point‖ ≤
            constant * ‖point‖ ^ (-(rate + 2)) := by
  obtain ⟨rate, hrate, constant, hconstant, oldRadius, _holdRadius, hend, _helliptic, hbound⟩ :=
    endChart.exists_tail_metric_derivative_bounds data hdecay
  obtain ⟨inverseRadius, _hinverseRadius, hinverse⟩ :=
    endChart.exists_radius_inverseMetric_bound data hdecay
  let radius := max 1 (max oldRadius inverseRadius)
  have holdLe : oldRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hinverseLe : inverseRadius ≤ radius := (le_max_right _ _).trans (le_max_right _ _)
  let newConstant := 9 * (constant + constant ^ 2)
  have hnewConstant : 0 < newConstant := by dsimp only [newConstant]; positivity
  have hconstantLe : constant ≤ newConstant := by dsimp only [newConstant]; nlinarith [sq_nonneg constant]
  refine ⟨rate, hrate, newConstant, hnewConstant, radius, le_max_left _ _, hend.trans holdLe, ?_⟩
  intro point hpoint
  have hpointOne : 1 ≤ ‖point‖ := (le_max_left 1 _).trans hpoint.le
  have hpointPositive : 0 < ‖point‖ := zero_lt_one.trans_le hpointOne
  have htarget : point ∈ endChart.chart.target := by
    rw [endChart.chart_target]
    exact (hend.trans holdLe).trans_lt hpoint
  obtain ⟨_hprincipal, _hinverseValue, hfirst, hsecond, hinverseFirst, hconnection⟩ :=
    hbound point (holdLe.trans_lt hpoint)
  have hratePositive : 0 < rate := by linarith
  have hratePower : ‖point‖ ^ (-rate) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos zero_lt_one hpointOne (neg_nonpos.mpr hratePositive.le)
  have hsquarePower : (‖point‖ ^ (-(rate + 1))) ^ 2 ≤ ‖point‖ ^ (-(rate + 2)) := by
    calc
      _ = ‖point‖ ^ (-(rate + 2)) * ‖point‖ ^ (-rate) := by
        rw [pow_two, ← Real.rpow_add hpointPositive, ← Real.rpow_add hpointPositive]
        congr 1
        ring
      _ ≤ ‖point‖ ^ (-(rate + 2)) * 1 :=
        mul_le_mul_of_nonneg_left hratePower (Real.rpow_nonneg (norm_nonneg _) _)
      _ = _ := mul_one _
  refine ⟨hinverse point (hinverseLe.trans_lt hpoint), hinverseFirst.trans
    (mul_le_mul_of_nonneg_right hconstantLe (Real.rpow_nonneg (norm_nonneg _) _)), ?_⟩
  intro a i j
  constructor
  · exact (hconnection a i j).trans
      (mul_le_mul_of_nonneg_right hconstantLe (Real.rpow_nonneg (norm_nonneg _) _))
  · calc
      _ ≤ (9 / 2 : ℝ) *
          (‖(endChart.metricInCoordinates data point)⁻¹‖ *
            ‖fderiv ℝ (fderiv ℝ (endChart.metricInCoordinates data)) point‖ +
          ‖fderiv ℝ (endChart.metricInCoordinates data) point‖ *
            ‖fderiv ℝ (fun other => (endChart.metricInCoordinates data other)⁻¹) point‖) :=
        norm_fderiv_coordinateChristoffel_le
          (endChart.metricInCoordinates_contDiffAt data htarget)
          (endChart.metricInCoordinates_posDef data htarget).det_pos.ne' a i j
      _ ≤ (9 / 2 : ℝ) *
          (2 * (constant * ‖point‖ ^ (-(rate + 2))) +
          (constant * ‖point‖ ^ (-(rate + 1))) *
            (constant * ‖point‖ ^ (-(rate + 1)))) := by
        gcongr
        exact hinverse point (hinverseLe.trans_lt hpoint)
      _ = (9 / 2 : ℝ) * (2 * constant * ‖point‖ ^ (-(rate + 2)) +
          constant ^ 2 * (‖point‖ ^ (-(rate + 1))) ^ 2) := by ring
      _ ≤ (9 / 2 : ℝ) * (2 * constant * ‖point‖ ^ (-(rate + 2)) +
          constant ^ 2 * ‖point‖ ^ (-(rate + 2))) := by gcongr
      _ = ((9 / 2 : ℝ) * (2 * constant + constant ^ 2)) * ‖point‖ ^ (-(rate + 2)) := by ring
      _ ≤ newConstant * ‖point‖ ^ (-(rate + 2)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg point) _)
        dsimp only [newConstant]
        nlinarith [sq_nonneg constant]

theorem exists_coordinateLaplacianDrift_decay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ rate > (1 / 2 : ℝ),
      DerivativeDecay 1 (rate + 1) (coordinateLaplacianDrift (endChart.metricInCoordinates data)) := by
  obtain ⟨rate, hrate, constant, hconstant, radius, hradius, _hend, hbound⟩ :=
    endChart.exists_connection_derivative_decay data hdecay
  let bound := 18 * (1 + ‖coordinateDriftLift‖) * (constant + constant ^ 2)
  have hboundPositive : 0 < bound := by dsimp only [bound]; positivity
  have hcoefficient : ‖coordinateDriftLift‖ * (18 * constant) ≤ bound := by
    dsimp only [bound]
    nlinarith [norm_nonneg coordinateDriftLift,
      mul_nonneg (norm_nonneg coordinateDriftLift) (sq_nonneg constant)]
  have hcoefficientSecond : ‖coordinateDriftLift‖ * (9 * (2 * constant + constant ^ 2)) ≤ bound := by
    dsimp only [bound]
    nlinarith [norm_nonneg coordinateDriftLift,
      mul_nonneg (norm_nonneg coordinateDriftLift) (sq_nonneg constant)]
  refine ⟨rate, hrate, bound, hboundPositive, radius, zero_lt_one.trans_le hradius, ?_⟩
  intro order horder point hpoint
  obtain ⟨hinverse, hinverseFirst, hconnection⟩ := hbound point hpoint
  have hpointOne : 1 ≤ ‖point‖ := hradius.trans hpoint.le
  have hpointPositive : 0 < ‖point‖ := zero_lt_one.trans_le hpointOne
  have hratePower : ‖point‖ ^ (-rate) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos zero_lt_one hpointOne (by linarith)
  have hsquarePower : (‖point‖ ^ (-(rate + 1))) ^ 2 ≤ ‖point‖ ^ (-(rate + 2)) := by
    calc
      _ = ‖point‖ ^ (-(rate + 2)) * ‖point‖ ^ (-rate) := by
        rw [pow_two, ← Real.rpow_add hpointPositive, ← Real.rpow_add hpointPositive]
        congr 1
        ring
      _ ≤ ‖point‖ ^ (-(rate + 2)) * 1 :=
        mul_le_mul_of_nonneg_left hratePower (Real.rpow_nonneg (norm_nonneg _) _)
      _ = _ := mul_one _
  interval_cases order
  · simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero]
    calc
      _ ≤ ‖coordinateDriftLift‖ * (9 * ‖(endChart.metricInCoordinates data point)⁻¹‖ *
          (constant * ‖point‖ ^ (-(rate + 1)))) :=
        norm_coordinateLaplacianDrift_le (by positivity) (fun a i j => (hconnection a i j).1)
      _ ≤ ‖coordinateDriftLift‖ * (9 * 2 * (constant * ‖point‖ ^ (-(rate + 1)))) := by gcongr
      _ = (‖coordinateDriftLift‖ * (18 * constant)) * ‖point‖ ^ (-(rate + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoefficient (Real.rpow_nonneg (norm_nonneg _) _)
  · simp only [norm_iteratedFDeriv_one, Nat.cast_one]
    have htarget : point ∈ endChart.chart.target := by
      rw [endChart.chart_target]
      exact _hend.trans_lt hpoint
    calc
      _ ≤ ‖coordinateDriftLift‖ * (9 *
          (‖(endChart.metricInCoordinates data point)⁻¹‖ *
              (constant * ‖point‖ ^ (-(rate + 2))) +
            (constant * ‖point‖ ^ (-(rate + 1))) *
              ‖fderiv ℝ (fun other => (endChart.metricInCoordinates data other)⁻¹) point‖)) :=
        norm_fderiv_coordinateLaplacianDrift_le
          (endChart.metricInCoordinates_contDiffAt data htarget)
          (endChart.metricInCoordinates_posDef data htarget).det_pos.ne'
          (by positivity) (by positivity)
          (fun a i j => (hconnection a i j).1) (fun a i j => (hconnection a i j).2)
      _ ≤ ‖coordinateDriftLift‖ * (9 *
          (2 * (constant * ‖point‖ ^ (-(rate + 2))) +
            (constant * ‖point‖ ^ (-(rate + 1))) * (constant * ‖point‖ ^ (-(rate + 1))))) := by gcongr
      _ = ‖coordinateDriftLift‖ * (9 * (2 * constant * ‖point‖ ^ (-(rate + 2)) +
          constant ^ 2 * (‖point‖ ^ (-(rate + 1))) ^ 2)) := by ring
      _ ≤ ‖coordinateDriftLift‖ * (9 * (2 * constant * ‖point‖ ^ (-(rate + 2)) +
          constant ^ 2 * ‖point‖ ^ (-(rate + 2)))) := by gcongr
      _ = (‖coordinateDriftLift‖ * (9 * (2 * constant + constant ^ 2))) *
          ‖point‖ ^ (-(rate + 2)) := by ring
      _ ≤ bound * ‖point‖ ^ (-(rate + 2)) :=
        mul_le_mul_of_nonneg_right hcoefficientSecond (Real.rpow_nonneg (norm_nonneg point) _)
      _ = bound * ‖point‖ ^ (-(rate + 1 + 1)) := by congr 2; ring

end AsymptoticEnd

end

end JSPPenrose
