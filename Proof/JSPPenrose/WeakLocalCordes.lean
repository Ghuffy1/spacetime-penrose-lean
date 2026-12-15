module

public import JSPPenrose.WeakHessianCutoff

/-! The compact weak Cordes estimate applied to an actual local weak Hessian. -/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Topology
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

def localPrincipalExtension (region : Opens SpatialPoint) (coefficient : TensorField) : TensorField := by
  classical
  exact (region : Set SpatialPoint).piecewise coefficient (fun _ => 1)

theorem localPrincipalExtension_entry_measurable
    (region : Opens SpatialPoint) (coefficient : TensorField)
    (hcoefficient : ∀ row column, AEStronglyMeasurable
      (fun point => coefficient point row column) (volume.restrict region))
    (row column : SpatialIndex) :
    AEStronglyMeasurable (fun point => localPrincipalExtension region coefficient point row column) volume := by
  classical
  have hpiece := AEStronglyMeasurable.piecewise region.isOpen.measurableSet.nullMeasurableSet
    (hcoefficient row column)
    (aestronglyMeasurable_const : AEStronglyMeasurable
      (fun _ : SpatialPoint => (1 : CovariantTensor) row column)
      (volume.restrict (region : Set SpatialPoint)ᶜ))
  have hequal : (fun point => localPrincipalExtension region coefficient point row column) =
      (region : Set SpatialPoint).piecewise (fun point => coefficient point row column)
        (fun _ => (1 : CovariantTensor) row column) := by
    funext point
    by_cases hpoint : point ∈ region <;> simp [localPrincipalExtension, hpoint]
  rw [hequal]
  exact hpiece

theorem localPrincipalExtension_defect
    (region : Opens SpatialPoint) (coefficient : TensorField) (defect : ℝ)
    (hclose : ∀ᵐ point ∂volume.restrict region,
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        (coefficient point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2) :
    ∀ᵐ point ∂volume,
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        (localPrincipalExtension region coefficient point row column -
          (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2 := by
  classical
  have hinside := (ae_restrict_iff' region.isOpen.measurableSet).mp hclose
  filter_upwards [hinside] with point hpoint
  by_cases hmem : point ∈ region
  · simpa only [localPrincipalExtension, piecewise_eq_of_mem (region : Set SpatialPoint)
      coefficient (fun _ => 1) hmem] using hpoint hmem
  · simp only [localPrincipalExtension, piecewise_eq_of_notMem (region : Set SpatialPoint)
      coefficient (fun _ => 1) hmem, sub_self, zero_pow two_ne_zero,
      Finset.sum_const_zero]
    exact sq_nonneg defect

theorem weak_local_cutoff_cordes
    (region : Opens SpatialPoint) (cutoff function : SpatialPoint → ℝ)
    (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hcutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff)
    (hcompact : HasCompactSupport cutoff) (hsupport : tsupport cutoff ⊆ region)
    (hfunction : MemLp function 2 (volume.restrict region))
    (hfirstMem : ∀ row, MemLp (first row) 2 (volume.restrict region))
    (hsecondMem : ∀ row column, MemLp (second row column) 2 (volume.restrict region))
    (hfirst : HasWeakFDerivOn region function (gradCLM first) volume)
    (hsecond : ∀ row, HasWeakFDerivOn region (first row) (gradCLM (second row)) volume)
    (coefficient : TensorField)
    (hcoefficient : ∀ row column, AEStronglyMeasurable
      (fun point => coefficient point row column) (volume.restrict region))
    (defect : ℝ) (hdefect : 0 ≤ defect) (hdefectSmall : defect < 1)
    (hclose : ∀ᵐ point ∂volume.restrict region,
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        (coefficient point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2) :
    (1 - defect) ^ 2 * (∫ point, weakHessianSquare
      (cutoffSecond cutoff function first second) point) ≤
        ∫ point, weakPrincipalValue (localPrincipalExtension region coefficient)
          (cutoffSecond cutoff function first second) point ^ 2 := by
  obtain ⟨hvalue, hsupportValue, hfirstGlobal, hsecondGlobal, hfirstWeak, hsecondWeak⟩ :=
    cutoff_global_weak_hessian region cutoff function first second hcutoff hcompact hsupport
      hfunction hfirstMem hsecondMem hfirst hsecond
  exact weak_compact_hessian_energy_le_of_frobenius_defect
    (cutoffScalar cutoff function) (cutoffFirst cutoff function first)
    (cutoffSecond cutoff function first second) hvalue hsupportValue hfirstGlobal hsecondGlobal
    hfirstWeak hsecondWeak (localPrincipalExtension region coefficient)
    (localPrincipalExtension_entry_measurable region coefficient hcoefficient)
    defect hdefect hdefectSmall (localPrincipalExtension_defect region coefficient defect hclose)

theorem cutoffSecond_eq_on_plateau
    (cutoff function : SpatialPoint → ℝ) (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (plateau : Opens SpatialPoint) (hequal : ∀ point ∈ plateau, cutoff point = 1) :
    ∀ point ∈ plateau, ∀ row column,
      cutoffSecond cutoff function first second row column point = second row column point := by
  have hfirstZero (point : SpatialPoint) (hpoint : point ∈ plateau) (row : SpatialIndex) :
      partialD row cutoff point = 0 := by
    have hnear : cutoff =ᶠ[𝓝 point] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (plateau.isOpen.mem_nhds hpoint) fun other hother => hequal other hother
    have hderivative := hnear.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ cutoff point (spatialDirection row) = 0
    rw [hderivative, fderiv_const_apply, ContinuousLinearMap.zero_apply]
  intro point hpoint row column
  have hnear : partialD row cutoff =ᶠ[𝓝 point] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (plateau.isOpen.mem_nhds hpoint) fun other hother =>
      hfirstZero other hother row
  have hsecondZero : partialD column (partialD row cutoff) point = 0 := by
    have hderivative := hnear.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (partialD row cutoff) point (spatialDirection column) = 0
    rw [hderivative, fderiv_const_apply, ContinuousLinearMap.zero_apply]
  simp only [cutoffSecond, hequal point hpoint, hfirstZero point hpoint row,
    hfirstZero point hpoint column, hsecondZero, zero_mul, one_mul, add_zero]

theorem hessian_energy_on_plateau_le_cutoff_energy
    (cutoff function : SpatialPoint → ℝ) (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (plateau : Opens SpatialPoint) (hequal : ∀ point ∈ plateau, cutoff point = 1)
    (hsecond : ∀ row column,
      MemLp (cutoffSecond cutoff function first second row column) 2 volume) :
    (∫ point in (plateau : Set SpatialPoint), weakHessianSquare second point) ≤
      ∫ point, weakHessianSquare (cutoffSecond cutoff function first second) point := by
  have hintegrable : Integrable
      (weakHessianSquare (cutoffSecond cutoff function first second)) volume := by
    exact integrable_finsetSum _ fun row _ =>
      integrable_finsetSum _ fun column _ => (hsecond row column).integrable_sq
  calc
    _ = ∫ point in (plateau : Set SpatialPoint),
        weakHessianSquare (cutoffSecond cutoff function first second) point := by
      apply setIntegral_congr_fun plateau.isOpen.measurableSet
      intro point hpoint
      simp only [weakHessianSquare,
        cutoffSecond_eq_on_plateau cutoff function first second plateau hequal point hpoint]
    _ ≤ _ := setIntegral_le_integral hintegrable
      (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem cutoff_principal_equation
    (region : Opens SpatialPoint) (cutoff function source : SpatialPoint → ℝ)
    (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (coefficient : TensorField)
    (hequation : ∀ᵐ point ∂volume.restrict region,
      weakPrincipalValue coefficient second point = source point) :
    ∀ᵐ point ∂volume.restrict region,
      weakPrincipalValue (localPrincipalExtension region coefficient)
        (cutoffSecond cutoff function first second) point =
          cutoff point * source point - ∑ row : SpatialIndex, ∑ column : SpatialIndex,
            coefficient point row column *
              (partialD column cutoff point * first row point +
                partialD row cutoff point * first column point +
                partialD column (partialD row cutoff) point * function point) := by
  classical
  filter_upwards [hequation, ae_restrict_mem region.isOpen.measurableSet] with point hpoint hmem
  have hcoefficient : localPrincipalExtension region coefficient point = coefficient point := by
    simp only [localPrincipalExtension,
      piecewise_eq_of_mem (region : Set SpatialPoint) coefficient (fun _ => 1) hmem]
  have halgebra : weakPrincipalValue (localPrincipalExtension region coefficient)
        (cutoffSecond cutoff function first second) point =
      cutoff point * weakPrincipalValue coefficient second point -
        ∑ row : SpatialIndex, ∑ column : SpatialIndex, coefficient point row column *
          (partialD column cutoff point * first row point +
            partialD row cutoff point * first column point +
            partialD column (partialD row cutoff) point * function point) := by
    have hentry (row column : SpatialIndex) :
        coefficient point row column * cutoffSecond cutoff function first second row column point =
          cutoff point * (coefficient point row column * second row column point) +
            coefficient point row column *
              (partialD column cutoff point * first row point +
                partialD row cutoff point * first column point +
                partialD column (partialD row cutoff) point * function point) := by
      unfold cutoffSecond
      ring
    unfold weakPrincipalValue matrixContraction
    rw [hcoefficient]
    simp_rw [hentry]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [halgebra, hpoint]

end

end JSPPenrose.CompactFlatHessian
