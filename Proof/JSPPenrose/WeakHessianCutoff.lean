module

public import JSPPenrose.WeakCompactCordes
public import EllipticPdes.Regularity.Caccioppoli
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Localization of actual weak second derivatives by a smooth compactly supported cutoff. -/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Topology
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

def cutoffScalar (cutoff function : SpatialPoint → ℝ) : SpatialPoint → ℝ :=
  fun point => cutoff point * function point

def cutoffFirst (cutoff function : SpatialPoint → ℝ)
    (first : SpatialIndex → SpatialPoint → ℝ) (row : SpatialIndex) : SpatialPoint → ℝ :=
  fun point => cutoff point * first row point + partialD row cutoff point * function point

def cutoffSecond (cutoff function : SpatialPoint → ℝ)
    (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (row column : SpatialIndex) : SpatialPoint → ℝ :=
  fun point => cutoff point * second row column point +
    partialD column cutoff point * first row point +
    partialD row cutoff point * first column point +
    partialD column (partialD row cutoff) point * function point

private theorem hasWeakFDerivOn_of_coordinates
    (region : Opens SpatialPoint) (function : SpatialPoint → ℝ)
    (first : SpatialIndex → SpatialPoint → ℝ)
    (hfirst : ∀ row, HasWeakLineDerivOn region (spatialDirection row)
      function (first row) volume) :
    HasWeakFDerivOn region function (gradCLM first) volume := by
  apply HasWeakFDerivOn.of_basis (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
    (hfirst 0).locallyIntegrableOn_fun
  intro row
  simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    gradCLM_apply_single, spatialDirection] using hfirst row

private theorem smooth_multiplier_memLp
    (region : Opens SpatialPoint) (multiplier function : SpatialPoint → ℝ)
    (hmultiplier : ContDiff ℝ (⊤ : ℕ∞) multiplier)
    (hcompact : HasCompactSupport multiplier) (hsupport : tsupport multiplier ⊆ region)
    (hfunction : MemLp function 2 (volume.restrict region)) :
    MemLp (fun point => multiplier point * function point) 2 volume := by
  classical
  have hindicator : MemLp ((region : Set SpatialPoint).indicator function) 2 volume :=
    (memLp_indicator_iff_restrict region.isOpen.measurableSet.nullMeasurableSet).2 hfunction
  have hproduct : MemLp (multiplier * (region : Set SpatialPoint).indicator function) 2 volume :=
    (hmultiplier.continuous.memLp_top_of_hasCompactSupport hcompact volume).mul hindicator
  have hequal : multiplier * (region : Set SpatialPoint).indicator function =
      fun point => multiplier point * function point := by
    funext point
    by_cases hpoint : point ∈ region
    · simp only [Pi.mul_apply, indicator_of_mem hpoint]
    · have hzero : multiplier point = 0 := image_eq_zero_of_notMem_tsupport
        (fun hmem => hpoint (hsupport hmem))
      simp only [Pi.mul_apply, indicator_of_notMem hpoint, hzero, zero_mul]
  rwa [hequal] at hproduct

private theorem cutoff_derivatives_zero
    (cutoff : SpatialPoint → ℝ) (point : SpatialPoint) (hpoint : point ∉ tsupport cutoff) :
    cutoff point = 0 ∧ (∀ row, partialD row cutoff point = 0) ∧
      ∀ row column, partialD column (partialD row cutoff) point = 0 := by
  refine ⟨image_eq_zero_of_notMem_tsupport hpoint, ?_, ?_⟩
  · intro row
    exact image_eq_zero_of_notMem_tsupport
      (fun hmem => hpoint (tsupport_partialD_subset row cutoff hmem))
  · intro row column
    exact image_eq_zero_of_notMem_tsupport fun hmem => hpoint
      (tsupport_partialD_subset row cutoff
        (tsupport_partialD_subset column (partialD row cutoff) hmem))

theorem cutoff_first_weak_derivative
    (region : Opens SpatialPoint) (cutoff function : SpatialPoint → ℝ)
    (first : SpatialIndex → SpatialPoint → ℝ)
    (hcutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff)
    (hfirst : HasWeakFDerivOn region function (gradCLM first) volume) :
    HasWeakFDerivOn region (cutoffScalar cutoff function)
      (gradCLM (cutoffFirst cutoff function first)) volume := by
  apply hasWeakFDerivOn_of_coordinates
  intro row
  have hrow : HasWeakLineDerivOn region (spatialDirection row) function (first row) volume := by
    simpa only [spatialDirection, gradCLM_apply_single] using hfirst (spatialDirection row)
  change HasWeakLineDerivOn region (EuclideanSpace.single row (1 : ℝ))
    (fun point => cutoff point * function point)
    (fun point => cutoff point * first row point +
      (fderiv ℝ cutoff point) (EuclideanSpace.single row (1 : ℝ)) * function point) volume
  simpa only [spatialDirection, smul_eq_mul] using hrow.smul_left hcutoff

theorem cutoff_second_weak_derivative
    (region : Opens SpatialPoint) (cutoff function : SpatialPoint → ℝ)
    (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hcutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff)
    (hfirst : HasWeakFDerivOn region function (gradCLM first) volume)
    (hsecond : ∀ row, HasWeakFDerivOn region (first row) (gradCLM (second row)) volume)
    (row : SpatialIndex) :
    HasWeakFDerivOn region (cutoffFirst cutoff function first row)
      (gradCLM (cutoffSecond cutoff function first second row)) volume := by
  apply hasWeakFDerivOn_of_coordinates
  intro column
  have hrow : HasWeakLineDerivOn region (spatialDirection column)
      (first row) (second row column) volume := by
    simpa only [spatialDirection, gradCLM_apply_single] using hsecond row (spatialDirection column)
  have hcolumn : HasWeakLineDerivOn region (spatialDirection column)
      function (first column) volume := by
    simpa only [spatialDirection, gradCLM_apply_single] using hfirst (spatialDirection column)
  have hproduct := (hrow.smul_left hcutoff).add
    (hcolumn.smul_left (contDiff_partialD hcutoff row))
  change HasWeakLineDerivOn region (EuclideanSpace.single column (1 : ℝ))
    (fun point => cutoff point * first row point + partialD row cutoff point * function point)
    (fun point => cutoff point * second row column point +
      partialD column cutoff point * first row point +
      partialD row cutoff point * first column point +
      partialD column (partialD row cutoff) point * function point) volume
  have hnormalized : HasWeakLineDerivOn region (EuclideanSpace.single column (1 : ℝ))
      ((fun point => cutoff point * first row point) +
        (fun point => partialD row cutoff point * function point))
      ((fun point => cutoff point * second row column point +
          partialD column cutoff point * first row point) +
        (fun point => partialD row cutoff point * first column point +
          partialD column (partialD row cutoff) point * function point)) volume := by
    simpa only [partialD, spatialDirection, smul_eq_mul] using hproduct
  have hinput : ((fun point => cutoff point * first row point) +
      (fun point => partialD row cutoff point * function point)) =
      (fun point => cutoff point * first row point + partialD row cutoff point * function point) := by
    funext point
    rfl
  have houtput : ((fun point => cutoff point * second row column point +
        partialD column cutoff point * first row point) +
      (fun point => partialD row cutoff point * first column point +
        partialD column (partialD row cutoff) point * function point)) =
      (fun point => cutoff point * second row column point +
        partialD column cutoff point * first row point +
        partialD row cutoff point * first column point +
        partialD column (partialD row cutoff) point * function point) := by
    funext point
    exact (add_assoc (cutoff point * second row column point +
      partialD column cutoff point * first row point)
      (partialD row cutoff point * first column point)
      (partialD column (partialD row cutoff) point * function point)).symm
  rw [hinput, houtput] at hnormalized
  exact hnormalized

theorem cutoff_global_weak_hessian
    (region : Opens SpatialPoint) (cutoff function : SpatialPoint → ℝ)
    (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hcutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff)
    (hcompact : HasCompactSupport cutoff) (hsupport : tsupport cutoff ⊆ region)
    (hfunction : MemLp function 2 (volume.restrict region))
    (hfirstMem : ∀ row, MemLp (first row) 2 (volume.restrict region))
    (hsecondMem : ∀ row column, MemLp (second row column) 2 (volume.restrict region))
    (hfirst : HasWeakFDerivOn region function (gradCLM first) volume)
    (hsecond : ∀ row, HasWeakFDerivOn region (first row) (gradCLM (second row)) volume) :
    MemLp (cutoffScalar cutoff function) 2 volume ∧
      HasCompactSupport (cutoffScalar cutoff function) ∧
      (∀ row, MemLp (cutoffFirst cutoff function first row) 2 volume) ∧
      (∀ row column, MemLp (cutoffSecond cutoff function first second row column) 2 volume) ∧
      HasWeakFDerivOn (⊤ : Opens SpatialPoint) (cutoffScalar cutoff function)
        (gradCLM (cutoffFirst cutoff function first)) volume ∧
      ∀ row, HasWeakFDerivOn (⊤ : Opens SpatialPoint) (cutoffFirst cutoff function first row)
        (gradCLM (cutoffSecond cutoff function first second row)) volume := by
  have hpartialCompact (row : SpatialIndex) : HasCompactSupport (partialD row cutoff) :=
    hasCompactSupport_partialD hcompact row
  have hpartialSupport (row : SpatialIndex) : tsupport (partialD row cutoff) ⊆ region :=
    (tsupport_partialD_subset row cutoff).trans hsupport
  have hfirstGlobal (row : SpatialIndex) :
      MemLp (cutoffFirst cutoff function first row) 2 volume := by
    have hleft := smooth_multiplier_memLp region cutoff (first row)
      hcutoff hcompact hsupport (hfirstMem row)
    have hright := smooth_multiplier_memLp region (partialD row cutoff) function
      (contDiff_partialD hcutoff row) (hpartialCompact row) (hpartialSupport row) hfunction
    change MemLp (fun point => cutoff point * first row point +
      partialD row cutoff point * function point) 2 volume
    have hequal : ((fun point => cutoff point * first row point) +
        (fun point => partialD row cutoff point * function point)) =
        (fun point => cutoff point * first row point + partialD row cutoff point * function point) := by
      funext point
      rfl
    simpa only [hequal] using hleft.add hright
  have hsecondGlobal (row column : SpatialIndex) :
      MemLp (cutoffSecond cutoff function first second row column) 2 volume := by
    have hmain := smooth_multiplier_memLp region cutoff (second row column)
      hcutoff hcompact hsupport (hsecondMem row column)
    have hcrossFirst := smooth_multiplier_memLp region (partialD column cutoff) (first row)
      (contDiff_partialD hcutoff column) (hpartialCompact column) (hpartialSupport column) (hfirstMem row)
    have hcrossSecond := smooth_multiplier_memLp region (partialD row cutoff) (first column)
      (contDiff_partialD hcutoff row) (hpartialCompact row) (hpartialSupport row) (hfirstMem column)
    have hlast := smooth_multiplier_memLp region (partialD column (partialD row cutoff)) function
      (contDiff_partialD (contDiff_partialD hcutoff row) column)
      (hasCompactSupport_partialD (hpartialCompact row) column)
      ((tsupport_partialD_subset column (partialD row cutoff)).trans (hpartialSupport row)) hfunction
    change MemLp (fun point => cutoff point * second row column point +
      partialD column cutoff point * first row point +
      partialD row cutoff point * first column point +
      partialD column (partialD row cutoff) point * function point) 2 volume
    have hequal : (((fun point => cutoff point * second row column point) +
        (fun point => partialD column cutoff point * first row point)) +
        (fun point => partialD row cutoff point * first column point)) +
        (fun point => partialD column (partialD row cutoff) point * function point) =
        (fun point => cutoff point * second row column point +
          partialD column cutoff point * first row point +
          partialD row cutoff point * first column point +
          partialD column (partialD row cutoff) point * function point) := by
      funext point
      rfl
    simpa only [hequal] using ((hmain.add hcrossFirst).add hcrossSecond).add hlast
  have hscalarZero (point : SpatialPoint) (hpoint : point ∉ tsupport cutoff) :
      cutoffScalar cutoff function point = 0 := by
    simp only [cutoffScalar, (cutoff_derivatives_zero cutoff point hpoint).1, zero_mul]
  have hfirstZero (point : SpatialPoint) (hpoint : point ∉ tsupport cutoff) (row : SpatialIndex) :
      cutoffFirst cutoff function first row point = 0 := by
    have hz := cutoff_derivatives_zero cutoff point hpoint
    simp only [cutoffFirst, hz.1, hz.2.1 row, zero_mul, zero_add]
  have hsecondZero (point : SpatialPoint) (hpoint : point ∉ tsupport cutoff)
      (row column : SpatialIndex) : cutoffSecond cutoff function first second row column point = 0 := by
    have hz := cutoff_derivatives_zero cutoff point hpoint
    simp only [cutoffSecond, hz.1, hz.2.1 row, hz.2.1 column, hz.2.2 row column, zero_mul, zero_add]
  refine ⟨smooth_multiplier_memLp region cutoff function hcutoff hcompact hsupport hfunction,
    HasCompactSupport.intro hcompact hscalarZero, hfirstGlobal, hsecondGlobal, ?_, ?_⟩
  · apply (cutoff_first_weak_derivative region cutoff function first hcutoff hfirst).top_of_forall_notMem_eq_zero
      hcompact hsupport hscalarZero
    intro point hpoint
    simp only [gradCLM, hfirstZero point hpoint, zero_smul, Finset.sum_const_zero]
  · intro row
    apply (cutoff_second_weak_derivative region cutoff function first second hcutoff hfirst hsecond row).top_of_forall_notMem_eq_zero
      hcompact hsupport (fun point hpoint => hfirstZero point hpoint row)
    intro point hpoint
    simp only [gradCLM, hsecondZero point hpoint row, zero_smul, Finset.sum_const_zero]

end

end JSPPenrose.CompactFlatHessian
