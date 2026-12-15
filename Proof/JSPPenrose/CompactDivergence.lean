module

public import JSPPenrose.EnergyFluxLimit
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
The integral of the divergence of a compactly supported C1 vector field.
The rectangular divergence theorem supplies the compact-support identity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff

abbrev CartesianPoint := SpatialIndex → ℝ

def cartesianDivergence (field : CartesianPoint → CartesianPoint) (x : CartesianPoint) : ℝ :=
  ∑ i, fderiv ℝ field x (Pi.single i 1) i

theorem integral_cartesianDivergence_eq_zero {field : CartesianPoint → CartesianPoint}
    (hfield : ContDiff ℝ 1 field) (hsupport : HasCompactSupport field) :
    ∫ x, cartesianDivergence field x = 0 := by
  obtain ⟨radius, hradius, hbound⟩ := hsupport.isBounded.exists_pos_norm_lt
  let lower : CartesianPoint := fun _ => -radius
  let upper : CartesianPoint := fun _ => radius
  have hcoordinate (x : CartesianPoint) (hx : x ∈ tsupport field) (i : SpatialIndex) :
      |x i| < radius := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans_lt (hbound x hx)
  have hcube : tsupport field ⊆ Icc lower upper := by
    intro x hx
    constructor
    · intro i
      exact (abs_lt.mp (hcoordinate x hx i)).1.le
    · intro i
      exact (abs_lt.mp (hcoordinate x hx i)).2.le
  have hface (i : SpatialIndex) (value : ℝ) (hvalue : |value| = radius)
      (y : Fin 2 → ℝ) : field (i.insertNth value y) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    have h := hcoordinate (i.insertNth value y) hx i
    simp only [Fin.insertNth_apply_same, hvalue, lt_self_iff_false] at h
  have hcontinuous : Continuous (cartesianDivergence field) := by
    apply continuous_finsetSum
    intro i _
    exact (continuous_apply i).comp
      ((hfield.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hbox : ∫ x in Icc lower upper, cartesianDivergence field x = 0 := by
    have hdiv := integral_divergence_of_hasFDerivAt_off_countable (n := 2) lower upper
      (show lower ≤ upper from fun _ => by dsimp [lower, upper]; linarith)
      field (fderiv ℝ field) ∅ countable_empty hfield.continuous.continuousOn
      (fun x _ => (hfield.differentiable one_ne_zero x).hasFDerivAt)
      (hcontinuous.continuousOn.integrableOn_compact isCompact_Icc)
    have hfront (i : SpatialIndex) :
        (∫ y in Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove),
          field (i.insertNth (upper i) y) i) = 0 := by
      apply integral_eq_zero_of_ae
      exact Filter.Eventually.of_forall fun y => by
        change field (i.insertNth (upper i) y) i = 0
        rw [hface i (upper i) (by dsimp [upper]; exact abs_of_pos hradius) y]
        rfl
    have hback (i : SpatialIndex) :
        (∫ y in Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove),
          field (i.insertNth (lower i) y) i) = 0 := by
      apply integral_eq_zero_of_ae
      exact Filter.Eventually.of_forall fun y => by
        change field (i.insertNth (lower i) y) i = 0
        rw [hface i (lower i) (by dsimp [lower]; rw [abs_neg, abs_of_pos hradius]) y]
        rfl
    simpa only [cartesianDivergence, hfront, hback, sub_self, Finset.sum_const_zero] using hdiv
  have hvanish (x : CartesianPoint) (hx : x ∉ Icc lower upper) : cartesianDivergence field x = 0 := by
    have hxSupport : x ∉ tsupport field := fun h => hx (hcube h)
    unfold cartesianDivergence
    rw [fderiv_of_notMem_tsupport ℝ hxSupport]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvanish]
  exact hbox

def spatialDivergence (field : SpatialPoint → CartesianPoint) (x : SpatialPoint) : ℝ :=
  ∑ i, fderiv ℝ field x (spatialDirection i) i

theorem continuous_spatialDivergence {field : SpatialPoint → CartesianPoint}
    (hfield : ContDiff ℝ 1 field) : Continuous (spatialDivergence field) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_apply i).comp
    ((hfield.continuous_fderiv one_ne_zero).clm_apply continuous_const)

theorem tsupport_spatialDivergence_subset (field : SpatialPoint → CartesianPoint) :
    tsupport (spatialDivergence field) ⊆ tsupport field := by
  apply closure_minimal _ (isClosed_tsupport field)
  intro x hx
  by_contra hout
  have hzero : spatialDivergence field x = 0 := by
    unfold spatialDivergence
    rw [fderiv_of_notMem_tsupport ℝ hout]
    simp
  exact hx hzero

theorem integrable_spatialDivergence {field : SpatialPoint → CartesianPoint}
    (hfield : ContDiff ℝ 1 field) (hsupport : HasCompactSupport field) :
    Integrable (spatialDivergence field) (volume : Measure SpatialPoint) := by
  apply (continuous_spatialDivergence hfield).integrable_of_hasCompactSupport
  exact hsupport.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_spatialDivergence_subset field)

theorem integral_spatialDivergence_eq_zero {field : SpatialPoint → CartesianPoint}
    (hfield : ContDiff ℝ 1 field) (hsupport : HasCompactSupport field) :
    ∫ x, spatialDivergence field x = 0 := by
  let coordinateEquiv : SpatialPoint ≃L[ℝ] CartesianPoint :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : SpatialIndex => ℝ)
  let coordinateField : CartesianPoint → CartesianPoint := field ∘ coordinateEquiv.symm
  have hcoordinateField : ContDiff ℝ 1 coordinateField := hfield.comp coordinateEquiv.symm.contDiff
  have hcoordinateSupport : HasCompactSupport coordinateField :=
    hsupport.comp_homeomorph coordinateEquiv.symm.toHomeomorph
  have hdirection (i : SpatialIndex) :
      coordinateEquiv.symm (Pi.single i 1) = spatialDirection i := by
    rfl
  have hderivative (y : CartesianPoint) :
      fderiv ℝ coordinateField y =
        (fderiv ℝ field (coordinateEquiv.symm y)).comp coordinateEquiv.symm.toContinuousLinearMap :=
    ((hfield.differentiable one_ne_zero _).hasFDerivAt.comp y coordinateEquiv.symm.hasFDerivAt).fderiv
  have hdivergence (y : CartesianPoint) : cartesianDivergence coordinateField y =
      spatialDivergence field (coordinateEquiv.symm y) := by
    unfold cartesianDivergence spatialDivergence
    rw [hderivative]
    simp only [ContinuousLinearMap.comp_apply]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun v : SpatialPoint => (fderiv ℝ field (coordinateEquiv.symm y)) v i) (hdirection i)
  have hmeasure := (PiLp.volume_preserving_toLp SpatialIndex).integral_comp
    coordinateEquiv.symm.toHomeomorph.measurableEmbedding (spatialDivergence field)
  calc
    (∫ x, spatialDivergence field x) =
        ∫ y : CartesianPoint, spatialDivergence field (coordinateEquiv.symm y) := hmeasure.symm
    _ = ∫ y : CartesianPoint, cartesianDivergence coordinateField y := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => (hdivergence y).symm
    _ = 0 := integral_cartesianDivergence_eq_zero hcoordinateField hcoordinateSupport

theorem spatialDivergence_smul {scalar : SpatialPoint → ℝ} {field : SpatialPoint → CartesianPoint}
    {x : SpatialPoint} (hscalar : DifferentiableAt ℝ scalar x)
    (hfield : DifferentiableAt ℝ field x) :
    spatialDivergence (fun y => scalar y • field y) x =
      (∑ i, partialDerivative i scalar x * field x i) + scalar x * spatialDivergence field x := by
  unfold spatialDivergence
  rw [fderiv_fun_smul hscalar hfield]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum, partialDerivative]
  ring

theorem contDiff_smul_of_support {scalar : SpatialPoint → ℝ}
    {field : SpatialPoint → CartesianPoint} (hscalar : ContDiff ℝ 1 scalar)
    (hfield : ∀ x ∈ tsupport scalar, ContDiffAt ℝ 1 field x) :
    ContDiff ℝ 1 (fun x => scalar x • field x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport scalar
  · exact hscalar.contDiffAt.smul (hfield x hx)
  · have hzero : scalar =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have hproduct : (fun y => scalar y • field y) =ᶠ[𝓝 x] (fun _ => (0 : CartesianPoint)) := by
      filter_upwards [hzero] with y hy
      simp only [hy, Pi.zero_apply, zero_smul]
    exact (contDiffAt_const (c := (0 : CartesianPoint))).congr_of_eventuallyEq hproduct

theorem spatialDivergence_smul_of_notMem_tsupport {scalar : SpatialPoint → ℝ}
    {field : SpatialPoint → CartesianPoint} {x : SpatialPoint} (hx : x ∉ tsupport scalar) :
    spatialDivergence (fun y => scalar y • field y) x =
      (∑ i, partialDerivative i scalar x * field x i) + scalar x * spatialDivergence field x := by
  have hzero : scalar =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hproduct : (fun y => scalar y • field y) =ᶠ[𝓝 x] (fun _ => (0 : CartesianPoint)) := by
    filter_upwards [hzero] with y hy
    simp only [hy, Pi.zero_apply, zero_smul]
  have hderiv : fderiv ℝ (fun y => scalar y • field y) x = 0 := by
    rw [hproduct.fderiv_eq]
    simp
  unfold spatialDivergence partialDerivative
  rw [hderiv, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]
  simp

theorem spatialDivergence_smul_of_support {scalar : SpatialPoint → ℝ}
    {field : SpatialPoint → CartesianPoint} (hscalar : ContDiff ℝ 1 scalar)
    (hfield : ∀ x ∈ tsupport scalar, ContDiffAt ℝ 1 field x) (x : SpatialPoint) :
    spatialDivergence (fun y => scalar y • field y) x =
      (∑ i, partialDerivative i scalar x * field x i) + scalar x * spatialDivergence field x := by
  by_cases hx : x ∈ tsupport scalar
  · exact spatialDivergence_smul (hscalar.differentiable one_ne_zero x)
      ((hfield x hx).differentiableAt one_ne_zero)
  · exact spatialDivergence_smul_of_notMem_tsupport hx

theorem integrable_spatial_integrationByParts_of_support {scalar : SpatialPoint → ℝ}
    {field : SpatialPoint → CartesianPoint} (hscalar : ContDiff ℝ 1 scalar)
    (hfield : ∀ x ∈ tsupport scalar, ContDiffAt ℝ 1 field x)
    (hsupport : HasCompactSupport scalar) :
    Integrable (fun x => (∑ i, partialDerivative i scalar x * field x i) +
      scalar x * spatialDivergence field x) (volume : Measure SpatialPoint) := by
  have hproduct := contDiff_smul_of_support hscalar hfield
  have hproductSupport : HasCompactSupport (fun x => scalar x • field x) := hsupport.smul_right
  exact (integrable_spatialDivergence hproduct hproductSupport).congr
    (Filter.Eventually.of_forall (spatialDivergence_smul_of_support hscalar hfield))

theorem integral_spatial_integrationByParts_of_support {scalar : SpatialPoint → ℝ}
    {field : SpatialPoint → CartesianPoint} (hscalar : ContDiff ℝ 1 scalar)
    (hfield : ∀ x ∈ tsupport scalar, ContDiffAt ℝ 1 field x)
    (hsupport : HasCompactSupport scalar) :
    (∫ x, (∑ i, partialDerivative i scalar x * field x i) +
      scalar x * spatialDivergence field x) = 0 := by
  have hproduct := contDiff_smul_of_support hscalar hfield
  have hproductSupport : HasCompactSupport (fun x => scalar x • field x) := hsupport.smul_right
  calc
    _ = ∫ x, spatialDivergence (fun y => scalar y • field y) x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        (spatialDivergence_smul_of_support hscalar hfield x).symm
    _ = 0 := integral_spatialDivergence_eq_zero hproduct hproductSupport

theorem integral_spatial_integrationByParts {scalar : SpatialPoint → ℝ}
    {field : SpatialPoint → CartesianPoint} (hscalar : ContDiff ℝ 1 scalar)
    (hfield : ContDiff ℝ 1 field) (hsupport : HasCompactSupport scalar) :
    (∫ x, (∑ i, partialDerivative i scalar x * field x i) +
      scalar x * spatialDivergence field x) = 0 :=
  integral_spatial_integrationByParts_of_support hscalar (fun _ _ => hfield.contDiffAt) hsupport

end

end JSPPenrose
