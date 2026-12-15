module

public import JSPPenrose.CompactDivergence
public import JSPPenrose.EmbeddedSurfaceMetric

/-!
Compactly supported divergence and integration by parts in the
two-dimensional coordinate space used by the induced surface metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff

abbrev CartesianSurfacePoint := Fin 2 → ℝ

def direction (index : Fin 2) : SurfacePoint := EuclideanSpace.single index 1

def partialDerivative (index : Fin 2) (function : SurfacePoint → ℝ) (point : SurfacePoint) : ℝ :=
  fderiv ℝ function point (direction index)

def cartesianDivergence (field : CartesianSurfacePoint → CartesianSurfacePoint)
    (point : CartesianSurfacePoint) : ℝ :=
  ∑ index, fderiv ℝ field point (Pi.single index 1) index

theorem integral_cartesianDivergence_eq_zero
    {field : CartesianSurfacePoint → CartesianSurfacePoint}
    (hfield : ContDiff ℝ 1 field) (hsupport : HasCompactSupport field) :
    (∫ point, cartesianDivergence field point) = 0 := by
  obtain ⟨radius, hradius, hbound⟩ := hsupport.isBounded.exists_pos_norm_lt
  let lower : CartesianSurfacePoint := fun _ => -radius
  let upper : CartesianSurfacePoint := fun _ => radius
  have hcoordinate (point : CartesianSurfacePoint) (hpoint : point ∈ tsupport field)
      (index : Fin 2) : |point index| < radius := by
    simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm point index).trans_lt (hbound point hpoint)
  have hboxSupport : tsupport field ⊆ Icc lower upper := by
    intro point hpoint
    constructor
    · intro index
      exact (abs_lt.mp (hcoordinate point hpoint index)).1.le
    · intro index
      exact (abs_lt.mp (hcoordinate point hpoint index)).2.le
  have hface (index : Fin 2) (value : ℝ) (hvalue : |value| = radius)
      (coordinate : Fin 1 → ℝ) : field (index.insertNth value coordinate) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hpoint
    have h := hcoordinate (index.insertNth value coordinate) hpoint index
    simp only [Fin.insertNth_apply_same, hvalue, lt_self_iff_false] at h
  have hcontinuous : Continuous (cartesianDivergence field) := by
    apply continuous_finsetSum
    intro index _
    exact (continuous_apply index).comp
      ((hfield.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hbox : (∫ point in Icc lower upper, cartesianDivergence field point) = 0 := by
    have hdivergence := integral_divergence_of_hasFDerivAt_off_countable (n := 1) lower upper
      (show lower ≤ upper from fun _ => by dsimp [lower, upper]; linarith)
      field (fderiv ℝ field) ∅ countable_empty hfield.continuous.continuousOn
      (fun point _ => (hfield.differentiable one_ne_zero point).hasFDerivAt)
      (hcontinuous.continuousOn.integrableOn_compact isCompact_Icc)
    have hfront (index : Fin 2) :
        (∫ coordinate in Icc (lower ∘ index.succAbove) (upper ∘ index.succAbove),
          field (index.insertNth (upper index) coordinate) index) = 0 := by
      apply integral_eq_zero_of_ae
      exact Eventually.of_forall fun coordinate => by
        change field (index.insertNth (upper index) coordinate) index = 0
        rw [hface index (upper index) (by dsimp [upper]; exact abs_of_pos hradius) coordinate]
        rfl
    have hback (index : Fin 2) :
        (∫ coordinate in Icc (lower ∘ index.succAbove) (upper ∘ index.succAbove),
          field (index.insertNth (lower index) coordinate) index) = 0 := by
      apply integral_eq_zero_of_ae
      exact Eventually.of_forall fun coordinate => by
        change field (index.insertNth (lower index) coordinate) index = 0
        rw [hface index (lower index) (by dsimp [lower]; rw [abs_neg, abs_of_pos hradius]) coordinate]
        rfl
    simpa only [cartesianDivergence, hfront, hback, sub_self, Finset.sum_const_zero] using hdivergence
  have houtside (point : CartesianSurfacePoint) (hpoint : point ∉ Icc lower upper) :
      cartesianDivergence field point = 0 := by
    have hnotSupport : point ∉ tsupport field := fun h => hpoint (hboxSupport h)
    unfold cartesianDivergence
    rw [fderiv_of_notMem_tsupport ℝ hnotSupport]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero houtside]
  exact hbox

def divergence (field : SurfacePoint → CartesianSurfacePoint) (point : SurfacePoint) : ℝ :=
  ∑ index, fderiv ℝ field point (direction index) index

theorem continuous_divergence {field : SurfacePoint → CartesianSurfacePoint}
    (hfield : ContDiff ℝ 1 field) : Continuous (divergence field) := by
  apply continuous_finsetSum
  intro index _
  exact (continuous_apply index).comp
    ((hfield.continuous_fderiv one_ne_zero).clm_apply continuous_const)

theorem tsupport_divergence_subset (field : SurfacePoint → CartesianSurfacePoint) :
    tsupport (divergence field) ⊆ tsupport field := by
  apply closure_minimal _ (isClosed_tsupport field)
  intro point hpoint
  by_contra houtside
  have hzero : divergence field point = 0 := by
    unfold divergence
    rw [fderiv_of_notMem_tsupport ℝ houtside]
    simp
  exact hpoint hzero

theorem integrable_divergence {field : SurfacePoint → CartesianSurfacePoint}
    (hfield : ContDiff ℝ 1 field) (hsupport : HasCompactSupport field) :
    Integrable (divergence field) (volume : Measure SurfacePoint) := by
  apply (continuous_divergence hfield).integrable_of_hasCompactSupport
  exact hsupport.of_isClosed_subset (isClosed_tsupport _) (tsupport_divergence_subset field)

theorem integral_divergence_eq_zero {field : SurfacePoint → CartesianSurfacePoint}
    (hfield : ContDiff ℝ 1 field) (hsupport : HasCompactSupport field) :
    (∫ point, divergence field point) = 0 := by
  let coordinateEquiv : SurfacePoint ≃L[ℝ] CartesianSurfacePoint :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  let coordinateField : CartesianSurfacePoint → CartesianSurfacePoint := field ∘ coordinateEquiv.symm
  have hcoordinateField : ContDiff ℝ 1 coordinateField := hfield.comp coordinateEquiv.symm.contDiff
  have hcoordinateSupport : HasCompactSupport coordinateField :=
    hsupport.comp_homeomorph coordinateEquiv.symm.toHomeomorph
  have hdirection (index : Fin 2) : coordinateEquiv.symm (Pi.single index 1) = direction index := rfl
  have hderivative (coordinate : CartesianSurfacePoint) :
      fderiv ℝ coordinateField coordinate =
        (fderiv ℝ field (coordinateEquiv.symm coordinate)).comp
          coordinateEquiv.symm.toContinuousLinearMap :=
    ((hfield.differentiable one_ne_zero _).hasFDerivAt.comp
      coordinate coordinateEquiv.symm.hasFDerivAt).fderiv
  have hdivergence (coordinate : CartesianSurfacePoint) :
      cartesianDivergence coordinateField coordinate = divergence field (coordinateEquiv.symm coordinate) := by
    unfold cartesianDivergence divergence
    rw [hderivative]
    simp only [ContinuousLinearMap.comp_apply]
    exact Finset.sum_congr rfl fun index _ =>
      congrArg (fun vector : SurfacePoint =>
        (fderiv ℝ field (coordinateEquiv.symm coordinate)) vector index) (hdirection index)
  have hmeasure := (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    coordinateEquiv.symm.toHomeomorph.measurableEmbedding (divergence field)
  calc
    (∫ point, divergence field point) =
        ∫ coordinate : CartesianSurfacePoint, divergence field (coordinateEquiv.symm coordinate) :=
      hmeasure.symm
    _ = ∫ coordinate : CartesianSurfacePoint, cartesianDivergence coordinateField coordinate := by
      apply integral_congr_ae
      exact Eventually.of_forall fun coordinate => (hdivergence coordinate).symm
    _ = 0 := integral_cartesianDivergence_eq_zero hcoordinateField hcoordinateSupport

theorem divergence_smul {scalar : SurfacePoint → ℝ} {field : SurfacePoint → CartesianSurfacePoint}
    {point : SurfacePoint} (hscalar : DifferentiableAt ℝ scalar point)
    (hfield : DifferentiableAt ℝ field point) :
    divergence (fun other => scalar other • field other) point =
      (∑ index, partialDerivative index scalar point * field point index) +
        scalar point * divergence field point := by
  unfold divergence
  rw [fderiv_fun_smul hscalar hfield]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum, partialDerivative]
  ring

theorem contDiff_smul_of_support {scalar : SurfacePoint → ℝ}
    {field : SurfacePoint → CartesianSurfacePoint} (hscalar : ContDiff ℝ 1 scalar)
    (hfield : ∀ point ∈ tsupport scalar, ContDiffAt ℝ 1 field point) :
    ContDiff ℝ 1 (fun point => scalar point • field point) := by
  apply contDiff_iff_contDiffAt.mpr
  intro point
  by_cases hpoint : point ∈ tsupport scalar
  · exact hscalar.contDiffAt.smul (hfield point hpoint)
  · have hzero : scalar =ᶠ[𝓝 point] 0 := notMem_tsupport_iff_eventuallyEq.mp hpoint
    have hproduct : (fun other => scalar other • field other) =ᶠ[𝓝 point]
        (fun _ => (0 : CartesianSurfacePoint)) := by
      filter_upwards [hzero] with other hother
      simp only [hother, Pi.zero_apply, zero_smul]
    exact (contDiffAt_const (c := (0 : CartesianSurfacePoint))).congr_of_eventuallyEq hproduct

theorem divergence_smul_of_support {scalar : SurfacePoint → ℝ}
    {field : SurfacePoint → CartesianSurfacePoint} (hscalar : ContDiff ℝ 1 scalar)
    (hfield : ∀ point ∈ tsupport scalar, ContDiffAt ℝ 1 field point) (point : SurfacePoint) :
    divergence (fun other => scalar other • field other) point =
      (∑ index, partialDerivative index scalar point * field point index) +
        scalar point * divergence field point := by
  by_cases hpoint : point ∈ tsupport scalar
  · exact divergence_smul (hscalar.differentiable one_ne_zero point)
      ((hfield point hpoint).differentiableAt one_ne_zero)
  · have hzero : scalar =ᶠ[𝓝 point] 0 := notMem_tsupport_iff_eventuallyEq.mp hpoint
    have hproduct : (fun other => scalar other • field other) =ᶠ[𝓝 point]
        (fun _ => (0 : CartesianSurfacePoint)) := by
      filter_upwards [hzero] with other hother
      simp only [hother, Pi.zero_apply, zero_smul]
    have hderivative : fderiv ℝ (fun other => scalar other • field other) point = 0 := by
      rw [hproduct.fderiv_eq]
      simp
    unfold divergence partialDerivative
    rw [hderivative, fderiv_of_notMem_tsupport ℝ hpoint, image_eq_zero_of_notMem_tsupport hpoint]
    simp

theorem integrable_integrationByParts_of_support {scalar : SurfacePoint → ℝ}
    {field : SurfacePoint → CartesianSurfacePoint} (hscalar : ContDiff ℝ 1 scalar)
    (hfield : ∀ point ∈ tsupport scalar, ContDiffAt ℝ 1 field point)
    (hsupport : HasCompactSupport scalar) :
    Integrable (fun point => (∑ index, partialDerivative index scalar point * field point index) +
      scalar point * divergence field point) (volume : Measure SurfacePoint) := by
  have hproduct := contDiff_smul_of_support hscalar hfield
  have hproductSupport : HasCompactSupport (fun point => scalar point • field point) :=
    hsupport.smul_right
  exact (integrable_divergence hproduct hproductSupport).congr
    (Eventually.of_forall (divergence_smul_of_support hscalar hfield))

theorem integral_integrationByParts_of_support {scalar : SurfacePoint → ℝ}
    {field : SurfacePoint → CartesianSurfacePoint} (hscalar : ContDiff ℝ 1 scalar)
    (hfield : ∀ point ∈ tsupport scalar, ContDiffAt ℝ 1 field point)
    (hsupport : HasCompactSupport scalar) :
    (∫ point, (∑ index, partialDerivative index scalar point * field point index) +
      scalar point * divergence field point) = 0 := by
  have hproduct := contDiff_smul_of_support hscalar hfield
  have hproductSupport : HasCompactSupport (fun point => scalar point • field point) :=
    hsupport.smul_right
  calc
    _ = ∫ point, divergence (fun other => scalar other • field other) point := by
      apply integral_congr_ae
      exact Eventually.of_forall fun point =>
        (divergence_smul_of_support hscalar hfield point).symm
    _ = 0 := integral_divergence_eq_zero hproduct hproductSupport

end

end JSPPenrose.SurfaceCalculus
