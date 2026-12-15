module

public import JSPPenrose.FiniteBilinearSmoothness
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
Prescribed positive coordinate metric and symmetric coordinate tensor on a
manifold covered by one smooth Euclidean chart. The forms are pulled back
through the actual chart derivative. Their coordinate matrices are recovered
exactly, and the chart covering proves that the manifold boundary is empty.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoordinateInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology Matrix.Norms.Elementwise

def matrixForm (matrix : CovariantTensor) :
    SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ :=
  ∑ i : SpatialIndex, ∑ j : SpatialIndex, matrix i j •
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (PiLp.proj 2 (fun _ : SpatialIndex => ℝ) i)
      (PiLp.proj 2 (fun _ : SpatialIndex => ℝ) j)

theorem matrixForm_apply (matrix : CovariantTensor) (first second : SpatialPoint) :
    matrixForm matrix first second = ∑ i, ∑ j, matrix i j * first i * second j := by
  simp only [matrixForm, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.mul_apply', PiLp.proj_apply,
    smul_eq_mul, mul_assoc]

theorem matrixForm_direction (matrix : CovariantTensor) (i j : SpatialIndex) :
    matrixForm matrix (spatialDirection i) (spatialDirection j) = matrix i j := by
  simp [matrixForm_apply, spatialDirection, EuclideanSpace.single, PiLp.single_apply]

theorem matrixForm_symmetric (matrix : CovariantTensor)
    (hsymmetry : matrix.IsSymm) (first second : SpatialPoint) :
    matrixForm matrix first second = matrixForm matrix second first := by
  rw [matrixForm_apply, matrixForm_apply, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hsymmetry.apply i j]
  ring

theorem matrixForm_pos (matrix : CovariantTensor) (hpositive : matrix.PosDef)
    (vector : SpatialPoint) (hvector : vector ≠ 0) :
    0 < matrixForm matrix vector vector := by
  have hnonzero : (fun i : SpatialIndex => vector i) ≠ 0 := by
    intro hzero
    apply hvector
    ext i
    exact congrFun hzero i
  have h := hpositive.dotProduct_mulVec_pos hnonzero
  simpa only [matrixForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Pi.star_apply, star_trivial, mul_comm, mul_left_comm, mul_assoc] using h

theorem matrixForm_contDiff : ContDiff ℝ ∞ matrixForm := by
  apply contDiff_clm_apply_iff.mpr
  intro first
  apply contDiff_clm_apply_iff.mpr
  intro second
  simp only [matrixForm_apply]
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (((contDiff_apply ℝ (fun _ : SpatialIndex => ℝ) j).comp
    (contDiff_apply ℝ (fun _ : SpatialIndex => SpatialIndex → ℝ) i)).mul
      contDiff_const).mul contDiff_const

theorem positiveForm_isVonNBounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (form : E →L[ℝ] E →L[ℝ] ℝ)
    (hpositive : ∀ vector : E, vector ≠ 0 → 0 < form vector vector) :
    Bornology.IsVonNBounded ℝ {vector : E | form vector vector < 1} := by
  classical
  by_cases hnontrivial : Nontrivial E
  · letI : Nontrivial E := hnontrivial
    have hsphere : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere _ _
    obtain ⟨unit, hunit⟩ := exists_norm_eq E (by norm_num : (0 : ℝ) ≤ 1)
    have hunitMem : unit ∈ Metric.sphere (0 : E) 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hunit
    have hcontinuous : Continuous (fun vector : E => form vector vector) :=
      form.continuous.clm_apply continuous_id
    obtain ⟨minimum, hminimum, hbound⟩ :=
      hsphere.exists_isMinOn ⟨unit, hunitMem⟩ hcontinuous.continuousOn
    have hminimumNorm : ‖minimum‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hminimum
    have hminimumPositive : 0 < form minimum minimum := hpositive minimum (by
      intro hzero
      simp [hzero] at hminimumNorm)
    apply (NormedSpace.isVonNBounded_iff' ℝ).mpr
    refine ⟨Real.sqrt ((form minimum minimum)⁻¹), ?_⟩
    intro vector hvector
    change form vector vector < 1 at hvector
    by_cases hzero : vector = 0
    · simpa only [hzero, norm_zero] using Real.sqrt_nonneg ((form minimum minimum)⁻¹)
    have hnorm : 0 < ‖vector‖ := norm_pos_iff.mpr hzero
    have hscaledNorm : ‖(‖vector‖⁻¹ : ℝ) • vector‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
    have hscaledMem : (‖vector‖⁻¹ : ℝ) • vector ∈ Metric.sphere (0 : E) 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hscaledNorm
    have hminimumBound := hbound hscaledMem
    change form minimum minimum ≤ form ((‖vector‖⁻¹ : ℝ) • vector)
      ((‖vector‖⁻¹ : ℝ) • vector) at hminimumBound
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at hminimumBound
    have hquadratic : form minimum minimum * ‖vector‖ ^ 2 ≤ form vector vector := by
      calc
        form minimum minimum * ‖vector‖ ^ 2 ≤
            (‖vector‖⁻¹ * (‖vector‖⁻¹ * form vector vector)) * ‖vector‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hminimumBound (sq_nonneg ‖vector‖)
        _ = form vector vector := by field_simp [hnorm.ne'] <;> ring
    have hnormSq : ‖vector‖ ^ 2 ≤ (form minimum minimum)⁻¹ := by
      rw [inv_eq_one_div]
      apply (le_div_iff₀ hminimumPositive).mpr
      nlinarith only [hquadratic, hvector]
    exact Real.le_sqrt_of_sq_le hnormSq
  · letI : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnontrivial
    apply (NormedSpace.isVonNBounded_iff' ℝ).mpr
    refine ⟨0, ?_⟩
    intro vector _
    have : vector = 0 := Subsingleton.elim _ _
    simp [this]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def form (chart : SmoothCoordinateChart M) (tensor : TensorField) (point : M) :
    SpatialTangent point →L[ℝ] SpatialTangent point →L[ℝ] ℝ :=
  (matrixForm (tensor (chart.chart point))).bilinearComp
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point)
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point)

theorem form_smooth (chart : SmoothCoordinateChart M)
    (hsource : chart.chart.source = univ) (tensor : TensorField)
    (htensor : ContDiffOn ℝ ∞ tensor chart.chart.target) :
    ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        point (form chart tensor point)) := by
  intro center
  have hcenter : center ∈ chart.chart.source := hsource ▸ mem_univ center
  have hchart := chart.chart_smooth.contMDiffAt (chart.chart.open_source.mem_nhds hcenter)
  have htensorAt := htensor.contDiffAt
    (chart.chart.open_target.mem_nhds (chart.chart.map_source hcenter))
  have hmatrix := matrixForm_contDiff.comp_contMDiffAt
    (htensorAt.comp_contMDiffAt hchart)
  have hdifferential := hchart.mfderiv_const (m := ∞) (by simp)
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_bilinear_of_evaluations
  intro first second
  have hevaluation := (hmatrix.clm_apply
    (hdifferential.clm_apply (contMDiffAt_const (c := first)))).clm_apply
      (hdifferential.clm_apply (contMDiffAt_const (c := second)))
  apply hevaluation.congr_of_eventuallyEq
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) center
  have htrivialization : center ∈ trivialization.baseSet := mem_baseSet_trivializationAt _ _ _
  filter_upwards [trivialization.open_baseSet.mem_nhds htrivialization] with point hpoint
  have hdifferentialValue (vector : SpatialPoint) :
      inTangentCoordinates (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) id chart.chart
          (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart) center point vector =
        mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point
          (trivialization.symm point vector) := by
    simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      TangentBundle.continuousLinearMapAt_model_space, ContinuousLinearMap.comp_apply, id_eq]
    change (1 : SpatialPoint →L[ℝ] SpatialPoint)
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point
        (trivialization.symmL ℝ point vector)) = _
    simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      trivialization.symmL_apply hpoint]
  rw [_root_.inCoordinates_apply_eq₂ hpoint hpoint (by simp)]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply,
    form, ContinuousLinearMap.bilinearComp_apply, hdifferentialValue, Function.comp_apply]
  rfl

theorem form_symmetric (chart : SmoothCoordinateChart M) (tensor : TensorField)
    (hsymmetry : ∀ point ∈ chart.chart.target, (tensor point).IsSymm)
    {point : M} (hpoint : point ∈ chart.chart.source) (first second : SpatialTangent point) :
    form chart tensor point first second = form chart tensor point second first :=
  matrixForm_symmetric _ (hsymmetry _ (chart.chart.map_source hpoint)) _ _

theorem form_pos (chart : SmoothCoordinateChart M) (tensor : TensorField)
    (hpositive : ∀ point ∈ chart.chart.target, (tensor point).PosDef)
    {point : M} (hpoint : point ∈ chart.chart.source) (vector : SpatialTangent point)
    (hvector : vector ≠ 0) : 0 < form chart tensor point vector vector := by
  apply matrixForm_pos _ (hpositive _ (chart.chart.map_source hpoint))
  intro hzero
  change mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point vector = 0 at hzero
  apply hvector
  apply (chart.chart_differentiable.mfderiv hpoint).injective
  change mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point vector =
    mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point 0
  rw [hzero, map_zero]

theorem form_isVonNBounded (chart : SmoothCoordinateChart M) (tensor : TensorField)
    (hpositive : ∀ point ∈ chart.chart.target, (tensor point).PosDef)
    {point : M} (hpoint : point ∈ chart.chart.source) :
    Bornology.IsVonNBounded ℝ {vector : SpatialTangent point |
      form chart tensor point vector vector < 1} := by
  let inverse : SpatialPoint →L[ℝ] SpatialTangent point :=
    (chart.chart_differentiable.mfderiv hpoint).symm.toContinuousLinearMap
  have hbounded := (positiveForm_isVonNBounded
    (matrixForm (tensor (chart.chart point)))
    (matrixForm_pos _ (hpositive _ (chart.chart.map_source hpoint)))).image inverse
  apply hbounded.subset
  intro vector hvector
  refine ⟨mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point vector, hvector, ?_⟩
  exact (chart.chart_differentiable.mfderiv hpoint).symm_apply_apply vector

theorem boundary_eq_empty (chart : SmoothCoordinateChart M)
    (hsource : chart.chart.source = univ) : (𝓡∂ 3).boundary M = ∅ := by
  letI : BoundarylessManifold (𝓡∂ 3) M := ⟨by
    intro point
    have hpoint : point ∈ chart.chart.source := hsource ▸ mem_univ point
    have hsurjective : Function.Surjective
        (mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) chart.chart.symm (chart.chart point)) := by
      intro vector
      refine ⟨mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point vector, ?_⟩
      exact congrArg (fun derivative => derivative vector)
        (chart.chart_differentiable.symm_comp_deriv hpoint)
    have h := (chart.chart_differentiable.mdifferentiableAt_symm
      (chart.chart.map_source hpoint)).isInteriorPoint_of_surjective_mfderiv hsurjective
        (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, SpatialPoint))
          (x := chart.chart point))
    simpa only [chart.chart.left_inv hpoint] using h⟩
  exact ModelWithCorners.Boundaryless.boundary_eq_empty

def initialData (chart : SmoothCoordinateChart M) (hsource : chart.chart.source = univ)
    (metric tensor : TensorField) (hmetric : ContDiffOn ℝ ∞ metric chart.chart.target)
    (htensor : ContDiffOn ℝ ∞ tensor chart.chart.target)
    (hpositive : ∀ point ∈ chart.chart.target, (metric point).PosDef)
    (hsymmetry : ∀ point ∈ chart.chart.target, (tensor point).IsSymm) : SmoothInitialData M where
  metric := {
    inner := form chart metric
    symm := fun point => form_symmetric chart metric
      (fun coordinate hcoordinate => (hpositive coordinate hcoordinate).isHermitian.isSymm)
      (hsource ▸ mem_univ point)
    pos := fun point => form_pos chart metric hpositive (hsource ▸ mem_univ point)
    isVonNBounded := fun point => form_isVonNBounded chart metric hpositive
      (hsource ▸ mem_univ point)
    contMDiff := form_smooth chart hsource metric hmetric }
  secondFundamentalForm := form chart tensor
  tensor_symmetric := fun point => form_symmetric chart tensor hsymmetry (hsource ▸ mem_univ point)
  tensor_smooth := form_smooth chart hsource tensor htensor
  compact_boundary := by
    rw [boundary_eq_empty chart hsource]
    exact isCompact_empty

theorem form_inverseDifferential (chart : SmoothCoordinateChart M) (tensor : TensorField)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) (first second : SpatialPoint) :
    form chart tensor (chart.chart.symm point)
        (chart.inverseDifferential point first) (chart.inverseDifferential point second) =
      matrixForm (tensor point) first second := by
  have hdifferential (vector : SpatialPoint) :
      mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart (chart.chart.symm point)
        (chart.inverseDifferential point vector) = vector :=
    congrArg (fun derivative => derivative vector)
      (chart.chart_differentiable.comp_symm_deriv hpoint)
  change matrixForm (tensor (chart.chart (chart.chart.symm point)))
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart (chart.chart.symm point)
      (chart.inverseDifferential point first))
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart (chart.chart.symm point)
      (chart.inverseDifferential point second)) = _
  rw [chart.chart.right_inv hpoint]
  exact congrArg₂ (fun first second : SpatialPoint => matrixForm (tensor point) first second)
    (hdifferential first) (hdifferential second)

theorem initialData_metricInCoordinates
    (chart : SmoothCoordinateChart M) (hsource : chart.chart.source = univ)
    (metric tensor : TensorField) (hmetric : ContDiffOn ℝ ∞ metric chart.chart.target)
    (htensor : ContDiffOn ℝ ∞ tensor chart.chart.target)
    (hpositive : ∀ point ∈ chart.chart.target, (metric point).PosDef)
    (hsymmetry : ∀ point ∈ chart.chart.target, (tensor point).IsSymm)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    chart.metricInCoordinates (initialData chart hsource metric tensor hmetric htensor
      hpositive hsymmetry) point = metric point := by
  ext i j
  change form chart metric (chart.chart.symm point)
    (chart.inverseDifferential point (spatialDirection i))
    (chart.inverseDifferential point (spatialDirection j)) = metric point i j
  rw [form_inverseDifferential chart metric hpoint, matrixForm_direction]

theorem initialData_tensorInCoordinates
    (chart : SmoothCoordinateChart M) (hsource : chart.chart.source = univ)
    (metric tensor : TensorField) (hmetric : ContDiffOn ℝ ∞ metric chart.chart.target)
    (htensor : ContDiffOn ℝ ∞ tensor chart.chart.target)
    (hpositive : ∀ point ∈ chart.chart.target, (metric point).PosDef)
    (hsymmetry : ∀ point ∈ chart.chart.target, (tensor point).IsSymm)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    chart.tensorInCoordinates (initialData chart hsource metric tensor hmetric htensor
      hpositive hsymmetry) point = tensor point := by
  ext i j
  change form chart tensor (chart.chart.symm point)
    (chart.inverseDifferential point (spatialDirection i))
    (chart.inverseDifferential point (spatialDirection j)) = tensor point i j
  rw [form_inverseDifferential chart tensor hpoint, matrixForm_direction]

end

end JSPPenrose.CoordinateInitialData
