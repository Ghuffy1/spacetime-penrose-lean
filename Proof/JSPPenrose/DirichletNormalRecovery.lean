module

public import JSPPenrose.NormalHessianRecovery
public import JSPPenrose.ScalarHalfBallH4C2
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! A continuous upper normal Hessian quotient gives one-sided C2 regularity. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NeumannReflection

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology
open EllipticPdes.Sobolev EllipticPdes.Embedding

private theorem hasFDerivWithinAt_upper_closure
    (normal : SpatialIndex) (base : SpatialPoint) {radius outerRadius : ℝ}
    (hradii : radius < outerRadius)
    (function : SpatialPoint → ℝ) (derivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hfunction : ContinuousOn function (ball base outerRadius))
    (hderivative : ContinuousOn derivative (ball base outerRadius ∩ closedUpperHalfSpace normal))
    (hinterior : ∀ point ∈ openUpperHalfBall normal base outerRadius,
      HasFDerivAt function (derivative point) point)
    {point : SpatialPoint} (hpoint : point ∈ closedBall base radius ∩ closedUpperHalfSpace normal) :
    HasFDerivWithinAt function (derivative point)
      (closedBall base radius ∩ closedUpperHalfSpace normal) point := by
  let middle := (radius + outerRadius) / 2
  let upper := openUpperHalfBall normal base middle
  have hradiusMiddle : radius < middle := by dsimp [middle]; linarith
  have hmiddleOuter : middle < outerRadius := by dsimp [middle]; linarith
  have hupperSubset : upper ⊆ ball base outerRadius ∩ closedUpperHalfSpace normal :=
    fun other hother => ⟨ball_subset_ball hmiddleOuter.le hother.1, (show 0 < other normal from hother.2).le⟩
  have hclosureSubset : closure upper ⊆ closedBall base middle ∩ closedUpperHalfSpace normal := by
    apply closure_minimal
    · exact fun other hother => ⟨ball_subset_closedBall hother.1, (show 0 < other normal from hother.2).le⟩
    · exact isClosed_closedBall.inter (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have hclosedSubset : closedBall base radius ∩ closedUpperHalfSpace normal ⊆ closure upper := by
    intro other hother
    have hhalf : other ∈ closure (upperHalfSpace normal) := by
      simpa only [upperHalfSpace, closedUpperHalfSpace, closure_open_halfSpace, mem_setOf_eq] using hother.2
    have hball := closedBall_subset_ball hradiusMiddle hother.1
    have h := isOpen_ball.closure_inter ⟨hhalf, hball⟩
    simpa only [upper, openUpperHalfBall, inter_comm] using h
  have hdiff : DifferentiableOn ℝ function upper := by
    intro other hother
    exact (hinterior other ⟨ball_subset_ball hmiddleOuter.le hother.1, hother.2⟩).differentiableAt.differentiableWithinAt
  have hcontinuous : ∀ other ∈ closure upper, ContinuousWithinAt function upper other := by
    intro other hother
    exact (hfunction other (closedBall_subset_ball hmiddleOuter (hclosureSubset hother).1)).mono
      (fun other hother => (hupperSubset hother).1)
  have htendsto : Tendsto (fun other => fderiv ℝ function other) (𝓝[upper] point)
      (𝓝 (derivative point)) := by
    have hpointUpper : point ∈ ball base outerRadius ∩ closedUpperHalfSpace normal :=
      ⟨closedBall_subset_ball hradii hpoint.1, hpoint.2⟩
    apply ((hderivative point hpointUpper).mono hupperSubset).congr'
    filter_upwards [self_mem_nhdsWithin] with other hother
    exact (hinterior other ⟨ball_subset_ball hmiddleOuter.le hother.1, hother.2⟩).fderiv.symm
  have hconvex : Convex ℝ upper := (convex_ball base middle).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) normal).toLinearMap)
  exact (hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff hconvex
    (isOpen_openUpperHalfBall normal base middle) hcontinuous htendsto).mono hclosedSubset

theorem contDiffOn_two_upper_of_nondivergence
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 < radius) (innerRadius : ℝ)
    (hinner : 0 < innerRadius) (hradii : innerRadius < radius)
    (function : SpatialPoint → ℝ)
    (hfunction : ContDiffOn ℝ 1 function (ball base radius))
    (hessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hfirst : ∀ row, MemLp (partialD row function) 2 (volume.restrict (ball base radius)))
    (hsecond : ∀ row column, MemLp (hessian row column) 2 (volume.restrict (ball base radius)))
    (hweak : ∀ row, HasWeakGradOn (ball base radius) (partialD row function) (hessian row))
    (htangential : ∀ row, row ≠ normal → ContDiffOn ℝ 1 (partialD row function) (ball base radius))
    (principal : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (residual : SpatialPoint → ℝ)
    (hprincipal : ∀ row column, ContinuousOn (principal row column)
      (ball base radius ∩ closedUpperHalfSpace normal))
    (hresidual : ContinuousOn residual (ball base radius ∩ closedUpperHalfSpace normal))
    (hpositive : ∀ point ∈ ball base radius ∩ closedUpperHalfSpace normal, 0 < principal normal normal point)
    (hequation : ∀ᵐ point ∂volume.restrict (openUpperHalfBall normal base radius),
      (∑ row, ∑ column, principal row column point * hessian column row point) = residual point) :
    ContDiffOn ℝ 2 function (closedBall base innerRadius ∩ closedUpperHalfSpace normal) := by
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
  let upperHessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ :=
    fun row column point => if row = normal ∧ column = normal then normalValue point
      else knownHessian row column point
  have hupperHessianContinuous (row column : SpatialIndex) : ContinuousOn (upperHessian row column) upper := by
    by_cases hindices : row = normal ∧ column = normal
    · simpa only [upperHessian, if_pos hindices] using hnormalContinuous
    · simpa only [upperHessian, if_neg hindices] using (hknownContinuous row column).mono inter_subset_left
  have hupperHessian (row column : SpatialIndex) : hessian row column
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] upperHessian row column := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hknown, hnormalUpper]
      with point hknownPoint hnormalPoint
    rw [hknownPoint row column]
    by_cases hindices : row = normal ∧ column = normal
    · simpa only [upperHessian, if_pos hindices] using hnormalPoint
    · simp only [upperHessian, if_neg hindices]
  have hpartialContinuous (row : SpatialIndex) : ContinuousOn (partialD row function) region :=
    (hfunction.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const
  have hinterior (row : SpatialIndex) (point : SpatialPoint)
      (hpoint : point ∈ openUpperHalfBall normal base radius) :
      HasFDerivAt (partialD row function) (gradCLM (upperHessian row) point) point := by
    apply hasFDerivAt_of_continuous_weak_gradient (isOpen_openUpperHalfBall normal base radius)
      (partialD row function) (upperHessian row)
    · exact (hfirstIntegrable row).mono_set inter_subset_left
    · intro column
      exact ((hsecondIntegrable row column).mono_set inter_subset_left).congr (hupperHessian row column)
    · exact (hpartialContinuous row).mono inter_subset_left
    · intro column
      exact (hupperHessianContinuous row column).mono
        (fun y hpoint => ⟨hpoint.1, (show 0 < y normal from hpoint.2).le⟩)
    · exact ((hweak row).mono inter_subset_left).congr_ae EventuallyEq.rfl (hupperHessian row)
    · exact hpoint
  let compact := closedBall base innerRadius ∩ closedUpperHalfSpace normal
  have hcompactUpper : compact ⊆ upper :=
    fun _ hpoint => ⟨closedBall_subset_ball hradii hpoint.1, hpoint.2⟩
  have hcompactBall : compact ⊆ region := fun _ hpoint => (hcompactUpper hpoint).1
  have hunique : UniqueDiffOn ℝ compact := by
    apply uniqueDiffOn_convex ((convex_closedBall base innerRadius).inter
      ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj normal).toLinearMap))
    let point := base + (innerRadius / 2) • EuclideanSpace.single normal (1 : ℝ)
    have hpointBall : point ∈ ball base innerRadius := by
      rw [mem_ball, dist_eq_norm]
      simp only [point, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_eq_abs, abs_of_pos (half_pos hinner)]
      exact half_lt_self hinner
    have hpointNormal : 0 < point normal := by
      simp only [point, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ite_eq_left True.intro, mul_one, hbase, zero_add]
      exact half_pos hinner
    refine ⟨point, ?_⟩
    rw [interior_inter]
    exact ⟨mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (isOpen_ball.mem_nhds hpointBall) ball_subset_closedBall),
      mem_interior_iff_mem_nhds.mpr (mem_of_superset
        ((isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous).mem_nhds hpointNormal)
        (fun _ h => h.le))⟩
  have hpartialC1 (row : SpatialIndex) : ContDiffOn ℝ 1 (partialD row function) compact := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hunique]
    refine ⟨by simp, gradCLM (upperHessian row),
      contDiffOn_zero.mpr ((continuousOn_gradCLM (hupperHessianContinuous row)).mono hcompactUpper), ?_⟩
    intro point hpoint
    exact hasFDerivWithinAt_upper_closure normal base hradii (partialD row function)
      (gradCLM (upperHessian row)) (hpartialContinuous row)
      (continuousOn_gradCLM (hupperHessianContinuous row)) (hinterior row) hpoint
  have hfirstDerivative (point : SpatialPoint) (hpoint : point ∈ compact) :
      HasFDerivWithinAt function (gradCLM (fun row => partialD row function) point) compact point := by
    have hdiff := (hfunction.contDiffAt (isOpen_ball.mem_nhds (hcompactBall hpoint))).differentiableAt
      (by norm_num : (1 : ℕ∞ω) ≠ 0)
    have hequal : fderiv ℝ function point = gradCLM (fun row => partialD row function) point := by
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
      intro row
      simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        partialD, gradCLM_apply_single, ContinuousLinearMap.coe_coe]
    rw [← hequal]
    exact hdiff.hasFDerivAt.hasFDerivWithinAt
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hunique]
  exact ⟨by simp, gradCLM (fun row => partialD row function),
    contDiffOn_gradCLM hpartialC1, hfirstDerivative⟩

end

end JSPPenrose.NeumannReflection
