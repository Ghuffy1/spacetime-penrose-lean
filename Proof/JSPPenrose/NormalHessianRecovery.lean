module

public import JSPPenrose.ContinuousWeakHessianC2
public import JSPPenrose.EvenScalarPartialParity
public import JSPPenrose.SignedWeakReflectionParity
public import JSPPenrose.WeakHessianSymmetry
public import JSPPenrose.ScalarHalfBallFirstJetBound
public import JSPPenrose.ScalarInteriorH2

/-!
A continuous upper-half nondivergence equation determines the missing
normal-normal entry of a genuine weak Hessian. Tangential C1 regularity,
weak Hessian symmetry and scalar reflection parity then give C2 regularity
of the same C1 scalar on the full ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NeumannReflection

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology
open EllipticPdes.Sobolev EllipticPdes.Embedding

theorem contDiffOn_two_of_upper_nondivergence
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (function raw : SpatialPoint → ℝ)
    (hfunction : ContDiffOn ℝ 1 function (ball base radius))
    (heven : function =ᵐ[volume.restrict (ball base radius)] evenExtension normal raw)
    (hessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hfirst : ∀ row, MemLp (partialD row function) 2 (volume.restrict (ball base radius)))
    (hsecond : ∀ row column,
      MemLp (hessian row column) 2 (volume.restrict (ball base radius)))
    (hweak : ∀ row, HasWeakGradOn (ball base radius) (partialD row function) (hessian row))
    (htangential : ∀ row, row ≠ normal →
      ContDiffOn ℝ 1 (partialD row function) (ball base radius))
    (principal : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (residual : SpatialPoint → ℝ)
    (hprincipal : ∀ row column, ContinuousOn (principal row column)
      (ball base radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
    (hresidual : ContinuousOn residual
      (ball base radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
    (hpositive : ∀ point ∈ ball base radius ∩ {point : SpatialPoint | 0 ≤ point normal},
      0 < principal normal normal point)
    (hequation : ∀ᵐ point ∂volume.restrict (openUpperHalfBall normal base radius),
      (∑ row, ∑ column, principal row column point * hessian column row point) =
        residual point) :
    ContDiffOn ℝ 2 function (ball base radius) := by
  classical
  let region := ball base radius
  let upper := region ∩ {point : SpatialPoint | 0 ≤ point normal}
  letI : IsFiniteMeasure (volume.restrict region) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hfirstIntegrable (row : SpatialIndex) :
      IntegrableOn (partialD row function) region volume :=
    (hfirst row).integrable (by norm_num)
  have hsecondIntegrable (row column : SpatialIndex) :
      IntegrableOn (hessian row column) region volume :=
    (hsecond row column).integrable (by norm_num)
  have hfirstFrechet : EllipticPdes.HasWeakFDerivOn ⟨region, isOpen_ball⟩ function
      (gradCLM (fun row => partialD row function)) volume :=
    (hasWeakGradOn_iff_hasWeakFDerivOn isOpen_ball
      (hfunction.continuousOn.locallyIntegrableOn isOpen_ball.measurableSet)
      (fun row => (hfirstIntegrable row).locallyIntegrableOn)).mp
        (hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball hfunction)
  have hsecondFrechet (row : SpatialIndex) :
      EllipticPdes.HasWeakFDerivOn ⟨region, isOpen_ball⟩ (partialD row function)
        (gradCLM (hessian row)) volume :=
    (hasWeakGradOn_iff_hasWeakFDerivOn isOpen_ball
      (hfirstIntegrable row).locallyIntegrableOn
      (fun column => (hsecondIntegrable row column).locallyIntegrableOn)).mp (hweak row)
  have hsymmetry (row column : SpatialIndex) :
      hessian row column =ᵐ[volume.restrict region] hessian column row := by
    simpa only [gradCLM_apply_single] using! weak_hessian_symmetry
      ⟨region, isOpen_ball⟩ function (fun row => partialD row function)
      (fun row => gradCLM (hessian row)) hfirstFrechet hsecondFrechet row column
  have hclassical (row : SpatialIndex) (hrow : row ≠ normal) (column : SpatialIndex) :
      hessian row column =ᵐ[volume.restrict region] partialD column (partialD row function) := by
    have hcontinuous : ContinuousOn (partialD column (partialD row function)) region :=
      ((htangential row hrow).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply
        continuousOn_const
    exact ((hasWeakGradOn_iff.mp (hweak row)) column).ae_eq isOpen_ball
      (hsecondIntegrable row column).locallyIntegrableOn
      (hcontinuous.locallyIntegrableOn isOpen_ball.measurableSet)
      ((hasWeakGradOn_iff.mp
        (hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball (htangential row hrow))) column)
  let knownHessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ := fun row column point =>
    if row = normal then
      if column = normal then 0 else partialD normal (partialD column function) point
    else partialD column (partialD row function) point
  have hknownContinuous (row column : SpatialIndex) :
      ContinuousOn (knownHessian row column) region := by
    by_cases hrow : row = normal
    · by_cases hcolumn : column = normal
      · simpa only [knownHessian, if_pos hrow, if_pos hcolumn] using
          (continuousOn_const : ContinuousOn (fun _ : SpatialPoint => (0 : ℝ)) region)
      · simpa only [knownHessian, if_pos hrow, if_neg hcolumn] using!
          ((htangential column hcolumn).continuousOn_fderiv_of_isOpen
            isOpen_ball le_rfl).clm_apply (continuousOn_const (c := EuclideanSpace.single normal (1 : ℝ)))
    · simpa only [knownHessian, if_neg hrow] using!
        ((htangential row hrow).continuousOn_fderiv_of_isOpen
          isOpen_ball le_rfl).clm_apply (continuousOn_const (c := EuclideanSpace.single column (1 : ℝ)))
  have hknown : ∀ᵐ point ∂volume.restrict region, ∀ row column,
      hessian row column point =
        if row = normal ∧ column = normal then hessian normal normal point
        else knownHessian row column point := by
    apply ae_all_iff.mpr
    intro row
    apply ae_all_iff.mpr
    intro column
    by_cases hrow : row = normal
    · subst row
      by_cases hcolumn : column = normal
      · subst column
        exact Filter.Eventually.of_forall fun _ => by simp
      · simpa [knownHessian, hcolumn] using!
          (hsymmetry normal column).trans (hclassical column hcolumn normal)
    · simpa [knownHessian, hrow] using!
        hclassical row hrow column
  let offSum : SpatialPoint → ℝ := fun point =>
    ∑ row, ∑ column, principal row column point * knownHessian column row point
  let normalValue : SpatialPoint → ℝ := fun point =>
    (residual point - offSum point) / principal normal normal point
  have hoffContinuous : ContinuousOn offSum upper := by
    apply continuousOn_finsetSum Finset.univ
    intro row _
    apply continuousOn_finsetSum Finset.univ
    intro column _
    exact (hprincipal row column).mul ((hknownContinuous column row).mono inter_subset_left)
  have hnormalContinuous : ContinuousOn normalValue upper :=
    (hresidual.sub hoffContinuous).div (hprincipal normal normal)
      (fun point hpoint => ne_of_gt (hpositive point hpoint))
  have hnormalUpper : hessian normal normal
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] normalValue := by
    have hknownUpper := ae_restrict_of_ae_restrict_of_subset
      (show openUpperHalfBall normal base radius ⊆ region from inter_subset_left) hknown
    filter_upwards [hequation, hknownUpper,
      ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
      with point heq hknownPoint hpoint
    have hsplit :
        (∑ row, ∑ column, principal row column point * hessian column row point) =
          principal normal normal point * hessian normal normal point + offSum point := by
      calc
        _ = ∑ row, ∑ column,
            ((if row = normal ∧ column = normal then
                principal normal normal point * hessian normal normal point else 0) +
              principal row column point * knownHessian column row point) := by
          apply Finset.sum_congr rfl
          intro row _
          apply Finset.sum_congr rfl
          intro column _
          rw [hknownPoint column row]
          by_cases hrow : row = normal <;> by_cases hcolumn : column = normal <;>
            simp [hrow, hcolumn, knownHessian]
        _ = _ := by
          have hspike (row : SpatialIndex) :
              (∑ column : SpatialIndex, if row = normal ∧ column = normal then
                principal normal normal point * hessian normal normal point else 0) =
              if row = normal then principal normal normal point * hessian normal normal point
                else 0 := by
            by_cases hrow : row = normal <;> simp [hrow]
          simp only [Finset.sum_add_distrib, hspike]
          simp [offSum]
    have hnonzero : principal normal normal point ≠ 0 :=
      ne_of_gt (hpositive point ⟨hpoint.1, (show 0 < point normal from hpoint.2).le⟩)
    change hessian normal normal point =
      (residual point - offSum point) / principal normal normal point
    apply (eq_div_iff hnonzero).mpr
    rw [heq] at hsplit
    nlinarith only [hsplit]
  have hnormalEven : hessian normal normal =ᵐ[volume.restrict region]
      evenExtension normal normalValue :=
    normal_weak_derivative_eq_even_of_upper normal base hbase radius
      (partialD normal function) (hessian normal) (hfirst normal) (hsecond normal)
      (hweak normal) (normal_partial_odd_of_ae_even normal base hbase radius
        function raw hfunction heven) normalValue hnormalUpper
  let continuousHessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ :=
    fun row column point => if row = normal ∧ column = normal then
      evenExtension normal normalValue point else knownHessian row column point
  have hrealization (row column : SpatialIndex) : hessian row column
      =ᵐ[volume.restrict region] continuousHessian row column := by
    filter_upwards [hknown, hnormalEven] with point hknownPoint hnormalPoint
    change hessian row column point = if row = normal ∧ column = normal then
      evenExtension normal normalValue point else knownHessian row column point
    rw [hknownPoint row column]
    by_cases hindices : row = normal ∧ column = normal
    · simpa only [if_pos hindices] using hnormalPoint
    · simp only [if_neg hindices]
  have hcontinuous (row column : SpatialIndex) :
      ContinuousOn (continuousHessian row column) region := by
    by_cases hindices : row = normal ∧ column = normal
    · simpa only [continuousHessian, if_pos hindices] using
        evenExtension_continuousOn_ball normal radius base hbase hnormalContinuous
    · simpa only [continuousHessian, if_neg hindices] using hknownContinuous row column
  exact contDiffOn_two_of_continuous_weak_hessian isOpen_ball function hfunction continuousHessian
    hfirstIntegrable (fun row column => (hsecondIntegrable row column).congr (hrealization row column))
    hcontinuous (fun row => (hweak row).congr_ae Filter.EventuallyEq.rfl (hrealization row))

end

end JSPPenrose.NeumannReflection
