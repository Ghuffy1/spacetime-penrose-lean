module

public import JSPPenrose.ScalarCoefficientExtension
public import JSPPenrose.ScalarSourceL2Bound
public import EllipticPdes.Regularity.Local.InteriorH2

/-!
The normalized scalar equation in an interior coordinate chart gives an actual
local weak solution for a fixed globally extended elliptic operator. The local
H2 estimate then has a constant chosen before the scalar and its scale.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem partialD_eq_partialDerivative (index : SpatialIndex) (function : SpatialPoint → ℝ) :
    partialD index function = partialDerivative index function := rfl

theorem memLp_two_of_continuousOn_compact
    {region compact : Set SpatialPoint} (hregion : MeasurableSet region)
    (hcompact : IsCompact compact) (hsubset : region ⊆ compact)
    {function : SpatialPoint → ℝ} (hcontinuous : ContinuousOn function compact) :
    MemLp function 2 (volume.restrict region) := by
  let : IsFiniteMeasure (volume.restrict region) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hsubset).trans_lt hcompact.measure_lt_top⟩
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hcontinuous
  exact MemLp.of_bound ((hcontinuous.mono hsubset).aestronglyMeasurable hregion) bound
    ((ae_restrict_mem hregion).mono fun point hpoint => hbound point (hsubset hpoint))

namespace Elliptic

/-- Package the globally extended tensor as a divergence-form operator. -/
def fullOpOfMatrixExtension (coefficient : TensorField)
    (hsmooth : ContDiff ℝ ∞ coefficient) (ellipticity : ℝ)
    (helliptic : IsUniformlyElliptic (fun point => matrixCLM (coefficient point)) univ ellipticity)
    (bound : ℕ → ℝ) (hnonnegative : ∀ order, 0 ≤ bound order)
    (hbound : ∀ order point, ‖iteratedFDeriv ℝ order coefficient point‖ ≤ bound order) :
    FullEllipticOp 3 where
  a := coefficient
  lam := ellipticity
  Λ := bound 0
  lam_pos := helliptic.pos
  Λ_nonneg := hnonnegative 0
  measurable i j :=
    ((tensorEntryMap i j).continuous.comp hsmooth.continuous).measurable
  bdd i j := Eventually.of_forall fun point => by
    have hzero : ‖coefficient point‖ ≤ bound 0 := by
      simpa only [norm_iteratedFDeriv_zero] using hbound 0 point
    have hentry : |coefficient point i j| ≤ ‖coefficient point‖ := by
      simpa only [Real.norm_eq_abs] using
        (Matrix.norm_apply_le_norm (coefficient point) (i := i) (j := j))
    exact hentry.trans hzero
  elliptic := Eventually.of_forall fun point vector => by
    have h := helliptic.coercive point (mem_univ point) (WithLp.toLp 2 vector)
    have hnorm : ‖(WithLp.toLp 2 vector : SpatialPoint)‖ ^ 2 = ∑ i, vector i ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    rw [hnorm] at h
    refine h.trans_eq ?_
    rw [real_inner_comm, matrixCLM, Matrix.inner_toEuclideanCLM]
    change (∑ i, vector i * ∑ j, coefficient point i j * vector j) = _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  b := fun _ _ => 0
  c := fun _ => 0
  Bsup := 0
  Csup := 0
  Bsup_nonneg := le_rfl
  Csup_nonneg := le_rfl
  b_meas := fun _ => measurable_const
  c_meas := measurable_const
  b_bdd := fun _ => Eventually.of_forall fun _ => by simp
  c_bdd := Eventually.of_forall fun _ => by simp

set_option backward.isDefEq.respectTransparency true in
def isC1Coeff_of_smooth_matrix (principal : EllipticCoeff 3) (coefficient : TensorField)
    (hequal : principal.a = coefficient) (hsmooth : ContDiff ℝ ∞ coefficient)
    (bound : ℕ → ℝ) (hnonnegative : ∀ order, 0 ≤ bound order)
    (hbound : ∀ order point, ‖iteratedFDeriv ℝ order coefficient point‖ ≤ bound order) :
    IsC1Coeff (d := 3) principal :=
  set_option backward.isDefEq.respectTransparency false in by
    refine ⟨?_, bound 1, hnonnegative 1, ?_⟩
    · intro i j
      rw [hequal]
      exact (tensorEntryMap i j).contDiff.comp (hsmooth.of_le (by simp))
    · intro i j point
      have hfirst : ‖fderiv ℝ coefficient point‖ ≤ bound 1 := by
        simpa only [norm_iteratedFDeriv_one] using hbound 1 point
      change ‖fderiv ℝ (fun other => principal.a other i j) point‖ ≤ _
      rw [hequal]
      apply ContinuousLinearMap.opNorm_le_bound _ (hnonnegative 1)
      intro direction
      have hevaluation : fderiv ℝ (fun other => coefficient other i j) point direction =
          (fderiv ℝ coefficient point direction) i j := by
        exact congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative direction)
          ((tensorEntryMap i j).hasFDerivAt.comp point
            (hsmooth.differentiable (by simp) point).hasFDerivAt).fderiv
      rw [hevaluation]
      exact (Matrix.norm_apply_le_norm (fderiv ℝ coefficient point direction)
        (i := i) (j := j)).trans
        (((fderiv ℝ coefficient point).le_opNorm direction).trans
          (mul_le_mul_of_nonneg_right hfirst (norm_nonneg direction)))

end Elliptic

/-- The classical gradient satisfies the local distributional identity. -/
theorem hasWeakGradOn_of_coordinate_contDiffOn
    {region : Set SpatialPoint} (hregion : IsOpen region)
    {function : SpatialPoint → ℝ} (hsmooth : ContDiffOn ℝ 1 function region) :
    HasWeakGradOn region function (fun index => partialD index function) :=
  fun _ htest hsupport hsubset index =>
    setIntegral_mul_partialD_eq_neg hregion hsmooth htest hsupport hsubset index

/-- Convert the integral of the residual into the local weak formulation. -/
theorem localWeakSol_of_integral_residual
    (coefficient : TensorField) (hcoefficient : ContDiff ℝ ∞ coefficient)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (function source : SpatialPoint → ℝ)
    (hfunction : ContDiffOn ℝ 2 function region) (hsource : ContinuousOn source region)
    (hidentity : ∀ test : SpatialPoint → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test → tsupport test ⊆ region →
        (∫ point, (∑ i, ∑ j,
          coefficient point i j * partialD i function point * partialD j test point) -
            source point * test point) = 0) :
    LocalWeakSol region coefficient (fun _ _ => 0) (fun _ => 0) source function
      (fun index => partialD index function) := by
  intro test htest hsupport hsubset
  have hpartial (i : SpatialIndex) : ContinuousOn (partialD i function) region :=
    (hfunction.continuousOn_fderiv_of_isOpen hregion (by norm_num)).clm_apply continuousOn_const
  have htestPartial (j : SpatialIndex) : Continuous (partialD j test) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have htestPartialZero (point : SpatialPoint) (hpoint : point ∉ tsupport test) (j : SpatialIndex) :
      partialD j test point = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hpoint (tsupport_partialD_subset j test h))
  have hterm (i j : SpatialIndex) : Integrable (fun point =>
      coefficient point i j * partialD i function point * partialD j test point) :=
    integrable_of_tsupport_subset_compact _ (tsupport test) hsupport
      ((((tensorEntryMap i j).continuous.comp hcoefficient.continuous).continuousOn.mul
        ((hpartial i).mono hsubset)).mul (htestPartial j).continuousOn)
      (fun point hpoint => by
        by_contra houtside
        apply hpoint
        change coefficient point i j * partialD i function point * partialD j test point = 0
        rw [htestPartialZero point houtside j, mul_zero])
  have hsourceTerm : Integrable (fun point => source point * test point) :=
    integrable_of_tsupport_subset_compact _ (tsupport test) hsupport
      ((hsource.mono hsubset).mul htest.continuous.continuousOn)
      (fun point hpoint => by
        by_contra houtside
        apply hpoint
        change source point * test point = 0
        rw [image_eq_zero_of_notMem_tsupport houtside, mul_zero])
  have hsum : Integrable (fun point => ∑ i, ∑ j,
      coefficient point i j * partialD i function point * partialD j test point) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j
  have hzero := hidentity test htest hsupport hsubset
  rw [integral_sub hsum hsourceTerm] at hzero
  have hequality : (∫ point, ∑ i, ∑ j,
      coefficient point i j * partialD i function point * partialD j test point) =
        ∫ point, source point * test point := sub_eq_zero.mp hzero
  have htermRegion (i j : SpatialIndex) :
      (∫ point in region,
        coefficient point i j * partialD i function point * partialD j test point) =
      ∫ point, coefficient point i j * partialD i function point * partialD j test point :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun point hpoint => by
      rw [htestPartialZero point (fun h => hpoint (hsubset h)) j, mul_zero]
  have hsourceRegion : (∫ point in region, source point * test point) =
      ∫ point, source point * test point :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun point hpoint => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsubset h)), mul_zero]
  simp only [zero_mul, integral_zero, Finset.sum_const_zero, add_zero]
  simp_rw [htermRegion]
  rw [hsourceRegion]
  calc
    (∑ i, ∑ j, ∫ point,
        coefficient point i j * partialD i function point * partialD j test point) =
        ∫ point, ∑ i, ∑ j,
          coefficient point i j * partialD i function point * partialD j test point := by
      symm
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum _ (fun j _ => hterm i j)
    _ = ∫ point, source point * test point := hequality

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem normalized_scalar_localWeakSol
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function drift regularizer forcing : M → ℝ) (scale : ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (htarget : region ⊆ coordinateChart.chart.target)
    (coefficient : TensorField) (hcoefficient : ContDiff ℝ ∞ coefficient)
    (hequal : EqOn coefficient (weightedInverseMetric (coordinateChart.metricInCoordinates data)) region)
    (hfunction : ∀ point ∈ region,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (coordinateChart.chart.symm point))
    (hequation : ∀ point ∈ region,
      -data.laplacian function (coordinateChart.chart.symm point) =
        data.regularizedLaplacianSource function drift (fun other => scale * regularizer other)
          (fun other => scale * forcing other) (coordinateChart.chart.symm point)) :
    LocalWeakSol region coefficient (fun _ _ => 0) (fun _ => 0)
      (coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale)
      (function ∘ coordinateChart.chart.symm)
      (fun index => partialD index (function ∘ coordinateChart.chart.symm)) := by
  let coordinate := function ∘ coordinateChart.chart.symm
  let metric := coordinateChart.metricInCoordinates data
  have hcoordinate : ContDiffOn ℝ 2 coordinate region := fun point hpoint =>
    (coordinateChart.scalar_contDiffAt_of_contMDiffAt_two function (htarget hpoint)
      (hfunction point hpoint)).contDiffWithinAt
  apply localWeakSol_of_integral_residual coefficient hcoefficient region hregion coordinate
    (coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale)
    hcoordinate
    (coordinateChart.scaledCoordinateSource_continuousOn data function drift regularizer forcing
      scale hdrift hregularizer hforcing region htarget hfunction)
  intro test htest hsupport hsubset
  have hidentity := coordinateChart.integral_regularized_scalar_equation_test data function drift
    (fun other => scale * regularizer other) (fun other => scale * forcing other)
    test (htest.of_le (by simp)) hsupport (hsubset.trans htarget)
    (fun point hpoint => hfunction point (hsubset hpoint))
    (fun point hpoint => hequation point (hsubset hpoint))
  have hinverseSymmetric (point : SpatialPoint) (i j : SpatialIndex) :
      (metric point)⁻¹ i j = (metric point)⁻¹ j i := by
    have hsymm : (metric point).IsSymm := by
      ext i j
      exact coordinateChart.metricInCoordinates_symmetric data point j i
    exact congrArg (fun matrix : CovariantTensor => matrix j i) hsymm.inv
  convert hidentity using 1
  apply integral_congr_ae
  exact Eventually.of_forall fun point => by
    change (∑ i, ∑ j,
        coefficient point i j * partialD i coordinate point * partialD j test point) -
          coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale point *
            test point =
      (∑ i, partialDerivative i test point * laplacianFluxVector metric coordinate point i) -
        test point * Real.sqrt (metric point).det *
          data.regularizedLaplacianSource function drift (fun other => scale * regularizer other)
            (fun other => scale * forcing other) (coordinateChart.chart.symm point)
    by_cases hpoint : point ∈ tsupport test
    · rw [hequal (hsubset hpoint)]
      have hsum : (∑ i, ∑ j,
          weightedInverseMetric metric point i j * partialD i coordinate point * partialD j test point) =
          ∑ i, partialDerivative i test point * laplacianFluxVector metric coordinate point i := by
        simp only [laplacianFluxVector, weightedInverseMetric, Matrix.smul_apply,
          smul_eq_mul, Finset.mul_sum, partialD_eq_partialDerivative]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hinverseSymmetric point j i]
        ring
      rw [hsum]
      simp only [scaledCoordinateSource]
      ring
    · have htestZero := image_eq_zero_of_notMem_tsupport hpoint
      have hpartialZero (i : SpatialIndex) : partialD i test point = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hpoint (tsupport_partialD_subset i test h))
      simp only [htestZero, hpartialZero, ← partialD_eq_partialDerivative,
        mul_zero, zero_mul, Finset.sum_const_zero, sub_zero]

theorem coordinate_memLp_on_cutoff_one
    (coordinateChart : SmoothCoordinateChart M) (function : M → ℝ)
    (cutoff : SpatialPoint → ℝ) (hsupport : HasCompactSupport cutoff)
    (htarget : tsupport cutoff ⊆ coordinateChart.chart.target)
    (region : Set SpatialPoint) (hregion : MeasurableSet region)
    (hregionCutoff : ∀ point ∈ region, cutoff point = 1)
    (hfunction : ∀ point ∈ tsupport cutoff,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (coordinateChart.chart.symm point)) :
    MemLp (function ∘ coordinateChart.chart.symm) 2 (volume.restrict region) ∧
      ∀ index, MemLp (partialD index (function ∘ coordinateChart.chart.symm))
        2 (volume.restrict region) := by
  have hsubset : region ⊆ tsupport cutoff := by
    intro point hpoint
    apply subset_tsupport cutoff
    change cutoff point ≠ 0
    rw [hregionCutoff point hpoint]
    exact one_ne_zero
  have hcoordinate (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff) :
      ContDiffAt ℝ 2 (function ∘ coordinateChart.chart.symm) point :=
    coordinateChart.scalar_contDiffAt_of_contMDiffAt_two function (htarget hpoint)
      (hfunction point hpoint)
  refine ⟨memLp_two_of_continuousOn_compact hregion hsupport hsubset
    (fun point hpoint => (hcoordinate point hpoint).continuousAt.continuousWithinAt), ?_⟩
  intro index
  apply memLp_two_of_continuousOn_compact hregion hsupport hsubset
  intro point hpoint
  exact (((hcoordinate point hpoint).continuousAt_fderiv (by norm_num)).clm_apply
    continuousAt_const).continuousWithinAt

/-- The compact interior H2 bound follows from the normalized equation and a
scalar value bound. Every analytic constant is chosen before the scalar or scale. -/
theorem exists_uniform_interior_H2_on_cutoff_one
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (drift regularizer forcing : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (cutoff : SpatialPoint → ℝ) (hcutoff : ContDiff ℝ 2 cutoff)
    (hsupport : HasCompactSupport cutoff) (hnonempty : (tsupport cutoff).Nonempty)
    (htarget : tsupport cutoff ⊆ coordinateChart.chart.target)
    (region innerRegion : Set SpatialPoint) (hregion : IsOpen region)
    (hregionCutoff : ∀ point ∈ region, cutoff point = 1)
    (hinner : IsCompact innerRegion) (hinnerRegion : innerRegion ⊆ region) :
    ∃ constant ≥ (0 : ℝ), ∀ function : M → ℝ, ∀ scale bound : ℝ,
      0 ≤ bound → |scale| ≤ 1 →
      (∀ point ∈ tsupport cutoff,
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (coordinateChart.chart.symm point)) →
      (∀ point ∈ tsupport cutoff,
        -data.laplacian function (coordinateChart.chart.symm point) =
          data.regularizedLaplacianSource function drift (fun other => scale * regularizer other)
            (fun other => scale * forcing other) (coordinateChart.chart.symm point)) →
      (∀ point ∈ tsupport cutoff, |function (coordinateChart.chart.symm point)| ≤ bound) →
      ∃ hgradient : ∀ index, MemLp (partialD index (function ∘ coordinateChart.chart.symm))
          2 (volume.restrict region),
        ∀ k i : SpatialIndex, ∃ second : Lp ℝ 2 (volume.restrict innerRegion),
          HasWeakDerivOn innerRegion k
            (restrictL2 (Ω := innerRegion) (extendL2 hregion.measurableSet
              ((hgradient i).toLp (partialD i (function ∘ coordinateChart.chart.symm))))) second ∧
            ‖second‖ ≤ constant * (1 + bound) := by
  obtain ⟨coefficient, neighborhood, ellipticity, coefficientBound, hcoefficient,
    _, _, hsupportNeighborhood, _, _, hequal, _, helliptic, hboundNonnegative, hbound⟩ :=
    coordinateChart.exists_smooth_elliptic_density_extension data (tsupport cutoff)
      hsupport hnonempty htarget
  let Op : FullEllipticOp 3 := Elliptic.fullOpOfMatrixExtension coefficient hcoefficient ellipticity helliptic
    coefficientBound hboundNonnegative hbound
  have hOp : IsC1Coeff (d := 3) Op.toEllipticCoeff :=
    Elliptic.isC1Coeff_of_smooth_matrix Op.toEllipticCoeff coefficient rfl hcoefficient
      coefficientBound hboundNonnegative hbound
  obtain ⟨h2Constant, h2Nonnegative, h2Estimate⟩ :=
    interior_H2_estimate_W12 (n := 2) Op hregion hOp hinner hinnerRegion
  obtain ⟨sourceConstant, sourceNonnegative, sourceEstimate⟩ :=
    coordinateChart.exists_uniform_source_L2_on_cutoff_one data drift regularizer forcing
      hdrift hregularizer hforcing cutoff hcutoff hsupport hnonempty htarget
      region hregion.measurableSet hregionCutoff
  have hregionSupport : region ⊆ tsupport cutoff := by
    intro point hpoint
    apply subset_tsupport cutoff
    change cutoff point ≠ 0
    rw [hregionCutoff point hpoint]
    exact one_ne_zero
  let : IsFiniteMeasure (volume.restrict region) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hregionSupport).trans_lt hsupport.measure_lt_top⟩
  let oneMem : MemLp (fun _ : SpatialPoint => (1 : ℝ)) 2 (volume.restrict region) := memLp_const 1
  let unitClass : L2D region := oneMem.toLp (fun _ => 1)
  let constant := h2Constant * (Real.sqrt sourceConstant + ‖unitClass‖)
  refine ⟨constant, mul_nonneg h2Nonnegative (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), ?_⟩
  intro function scale bound hnonnegative hscale hfunction hequation hvalue
  obtain ⟨hfunctionL2, hgradient⟩ := coordinateChart.coordinate_memLp_on_cutoff_one function cutoff
    hsupport htarget region hregion.measurableSet hregionCutoff hfunction
  obtain ⟨hsourceL2, hsourceBound⟩ :=
    sourceEstimate function scale bound hnonnegative hscale hfunction hequation hvalue
  let coordinate := function ∘ coordinateChart.chart.symm
  let source := coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale
  let U : H1amb region := WithLp.toLp 2
    (Fin.cons (hfunctionL2.toLp coordinate) fun index => (hgradient index).toLp (partialD index coordinate))
  have hcoordinate : ContDiffOn ℝ 2 coordinate region := fun point hpoint =>
    (coordinateChart.scalar_contDiffAt_of_contMDiffAt_two function
      (htarget (hregionSupport hpoint)) (hfunction point (hregionSupport hpoint))).contDiffWithinAt
  have hlocal : LocalWeakSol region Op.a Op.b Op.c source coordinate (fun index => partialD index coordinate) :=
    coordinateChart.normalized_scalar_localWeakSol data function drift regularizer forcing scale
      hdrift hregularizer hforcing region hregion (hregionSupport.trans htarget)
      coefficient hcoefficient (hequal.mono (hregionSupport.trans hsupportNeighborhood))
      (fun point hpoint => hfunction point (hregionSupport hpoint))
      (fun point hpoint => hequation point (hregionSupport hpoint))
  have hweak : IsLocalWeakSolution Op region U (hsourceL2.toLp source) :=
    isLocalWeakSolution_of_localWeakSol Op hfunctionL2 hgradient hsourceL2
      (hasWeakGradOn_of_coordinate_contDiffOn hregion (hcoordinate.of_le (by norm_num))) hlocal
  have hfunctionBound : ‖hfunctionL2.toLp coordinate‖ ≤ bound * ‖unitClass‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hfunctionL2.coeFn_toLp, oneMem.coeFn_toLp,
      ae_restrict_mem hregion.measurableSet] with point hu hone hpoint
    rw [hu, hone]
    simpa only [coordinate, Function.comp_apply, Real.norm_eq_abs, abs_one, mul_one] using
      hvalue point (hregionSupport hpoint)
  have hsourceNorm : ‖hsourceL2.toLp source‖ ≤ Real.sqrt sourceConstant * (1 + bound) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (by linarith))).mp
    calc
      _ ≤ sourceConstant * (1 + bound ^ 2) := hsourceBound
      _ ≤ sourceConstant * (1 + bound) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) sourceNonnegative
      _ = (Real.sqrt sourceConstant * (1 + bound)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt sourceNonnegative]
  refine ⟨hgradient, ?_⟩
  intro k i
  obtain ⟨second, hsecond, hsecondBound⟩ := h2Estimate U (hsourceL2.toLp source) hweak k i
  refine ⟨second, hsecond, ?_⟩
  change ‖second‖ ≤ constant * (1 + bound)
  have hUzero : U 0 = hfunctionL2.toLp coordinate := rfl
  rw [hUzero] at hsecondBound
  calc
    ‖second‖ ≤ h2Constant * (‖hsourceL2.toLp source‖ + ‖hfunctionL2.toLp coordinate‖) := hsecondBound
    _ ≤ h2Constant * (Real.sqrt sourceConstant * (1 + bound) + bound * ‖unitClass‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hsourceNorm hfunctionBound) h2Nonnegative
    _ ≤ h2Constant * (Real.sqrt sourceConstant * (1 + bound) + (1 + bound) * ‖unitClass‖) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg unitClass)) _)
        h2Nonnegative
    _ = constant * (1 + bound) := by dsimp only [constant]; ring

end SmoothCoordinateChart

end

end JSPPenrose
