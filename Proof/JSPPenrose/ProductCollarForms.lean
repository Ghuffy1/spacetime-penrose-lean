module

public import JSPPenrose.SurfaceConnection
public import JSPPenrose.FiniteBilinearSmoothness
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Analysis.LocallyConvex.Bounded

/-!
Intrinsic collar metric and tensor on the actual tangent spaces of S times R.
The natural product model is used before transport to a three-dimensional collar chart.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

abbrev model := (𝓡 2).prod 𝓘(ℝ, ℝ)
abbrev Tangent (point : S × ℝ) := TangentSpace model point

def leafProjection (point : S × ℝ) : Tangent point →L[ℝ] SurfaceTangent point.1 :=
  (tangentSpaceCastModel (𝓡 2) point.1).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ SurfacePoint ℝ).comp
      (tangentSpaceCastModel model point).toContinuousLinearMap)

def timeProjection (point : S × ℝ) : Tangent point →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ SurfacePoint ℝ).comp
    (tangentSpaceCastModel model point).toContinuousLinearMap

private theorem leafProjection_apply (point : S × ℝ) (vector : Tangent point) :
    leafProjection point vector = vector.1 := rfl

private theorem timeProjection_apply (point : S × ℝ) (vector : Tangent point) :
    timeProjection point vector = vector.2 := rfl

private theorem bilinearForm_isVonNBounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (form : E →L[ℝ] E →L[ℝ] ℝ)
    (hpositive : ∀ vector : E, vector ≠ 0 → 0 < form vector vector) :
    Bornology.IsVonNBounded ℝ {vector : E | form vector vector < 1} := by
  classical
  by_cases hnontrivial : Nontrivial E
  · letI : Nontrivial E := hnontrivial
    have hsphere : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere _ _
    obtain ⟨unit, hunit⟩ := exists_norm_eq E (by norm_num : (0 : ℝ) ≤ 1)
    have hunitMem : unit ∈ Metric.sphere (0 : E) 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hunit
    have hcontinuous : Continuous (fun vector : E => form vector vector) :=
      (form.continuous.clm_apply continuous_id)
    obtain ⟨minimum, hminimum, hbound⟩ := hsphere.exists_isMinOn ⟨unit, hunitMem⟩ hcontinuous.continuousOn
    have hminimumNorm : ‖minimum‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hminimum
    have hminimumPositive : 0 < form minimum minimum := hpositive minimum (by
      intro hzero
      simp [hzero] at hminimumNorm)
    apply (NormedSpace.isVonNBounded_iff' ℝ).mpr
    refine ⟨Real.sqrt ((form minimum minimum)⁻¹), ?_⟩
    intro vector hvector
    by_cases hzero : vector = 0
    · simpa only [hzero, norm_zero] using Real.sqrt_nonneg ((form minimum minimum)⁻¹)
    have hnorm : 0 < ‖vector‖ := norm_pos_iff.mpr hzero
    have hscaledNorm : ‖(‖vector‖⁻¹ : ℝ) • vector‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
    have hscaledMem : (‖vector‖⁻¹ : ℝ) • vector ∈ Metric.sphere (0 : E) 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hscaledNorm
    have hminimumBound : form minimum minimum ≤
        form ((‖vector‖⁻¹ : ℝ) • vector) ((‖vector‖⁻¹ : ℝ) • vector) :=
      hbound hscaledMem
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
      change form vector vector < 1 at hvector
      nlinarith only [hquadratic, hvector]
    exact Real.le_sqrt_of_sq_le hnormSq
  · letI : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnontrivial
    apply (NormedSpace.isVonNBounded_iff' ℝ).mpr
    refine ⟨0, ?_⟩
    intro vector _
    have : vector = 0 := Subsingleton.elim _ _
    simp [this]

def metricForm (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ) (point : S × ℝ) : Tangent point →L[ℝ] Tangent point →L[ℝ] ℝ :=
  lapse point ^ 2 • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (E'' := Tangent point) (F'' := Tangent point)
      (timeProjection point)
      (timeProjection point) +
    Real.exp (2 * factor point) • (surface.inducedMetric data point.1).bilinearComp (E'' := Tangent point) (F'' := Tangent point)
      (leafProjection point)
      (leafProjection point)

def liftedCovector (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : (point : S × ℝ) → SurfaceTangent point.1) (point : S × ℝ) : Tangent point →L[ℝ] ℝ :=
  (surface.inducedMetric data point.1 (field point)).comp
    (leafProjection point)

def tensorForm (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1) (point : S × ℝ) :
    Tangent point →L[ℝ] Tangent point →L[ℝ] ℝ :=
  (lapse point ^ 2 * coefficient point + lapse point * normalCorrection point) •
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (E'' := Tangent point) (F'' := Tangent point)
        (timeProjection point)
        (timeProjection point) +
    lapse point • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (E'' := Tangent point) (F'' := Tangent point)
      (timeProjection point) (liftedCovector surface data field point) +
    lapse point • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (E'' := Tangent point) (F'' := Tangent point)
      (liftedCovector surface data field point) (timeProjection point) +
    (coefficient point * Real.exp (2 * factor point)) •
      (surface.inducedMetric data point.1).bilinearComp (E'' := Tangent point) (F'' := Tangent point)
        (leafProjection point)
        (leafProjection point)

theorem metricForm_apply (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ) (point : S × ℝ) (first second : Tangent point) :
    metricForm surface data lapse factor point first second =
      lapse point ^ 2 * first.2 * second.2 +
        Real.exp (2 * factor point) * surface.inducedMetric data point.1 first.1 second.1 := by
  change SurfacePoint × ℝ at first second
  simp +instances only [metricForm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.bilinearComp_apply, leafProjection_apply, timeProjection_apply,
    ContinuousLinearMap.mul_apply', smul_eq_mul]
  ring

theorem tensorForm_apply (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1) (point : S × ℝ) (first second : Tangent point) :
    tensorForm surface data lapse factor coefficient normalCorrection field point first second =
      (lapse point ^ 2 * coefficient point + lapse point * normalCorrection point) * first.2 * second.2 +
      lapse point * first.2 * surface.inducedMetric data point.1 (field point) second.1 +
      lapse point * second.2 * surface.inducedMetric data point.1 (field point) first.1 +
      coefficient point * Real.exp (2 * factor point) * surface.inducedMetric data point.1 first.1 second.1 := by
  change SurfacePoint × ℝ at first second
  simp +instances only [tensorForm, liftedCovector, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    leafProjection_apply, timeProjection_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
  ring

theorem metricForm_symmetric (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ) (point : S × ℝ) (first second : Tangent point) :
    metricForm surface data lapse factor point first second = metricForm surface data lapse factor point second first := by
  rw [metricForm_apply, metricForm_apply, surface.inducedMetric_symmetric data]
  ring

theorem tensorForm_symmetric (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1) (point : S × ℝ) (first second : Tangent point) :
    tensorForm surface data lapse factor coefficient normalCorrection field point first second =
      tensorForm surface data lapse factor coefficient normalCorrection field point second first := by
  rw [tensorForm_apply, tensorForm_apply,
    surface.inducedMetric_symmetric data point.1 first.1 second.1]
  ring

theorem metricForm_pos (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ) (point : S × ℝ) (hlapse : lapse point ≠ 0)
    (vector : Tangent point) (hvector : vector ≠ 0) :
    0 < metricForm surface data lapse factor point vector vector := by
  rw [metricForm_apply]
  have hleaf : 0 ≤ surface.inducedMetric data point.1 vector.1 vector.1 := by
    by_cases hzero : vector.1 = 0
    · simp [hzero]
    · exact (surface.inducedMetric_pos data point.1 vector.1 hzero).le
  by_cases hfirst : vector.1 = 0
  · have hsecond : vector.2 ≠ 0 := by
      intro hzero
      apply hvector
      exact Prod.ext hfirst hzero
    have hnormal : 0 < lapse point ^ 2 * vector.2 ^ 2 := mul_pos (sq_pos_of_ne_zero hlapse) (sq_pos_of_ne_zero hsecond)
    have hnonnegative := mul_nonneg (Real.exp_pos (2 * factor point)).le hleaf
    nlinarith only [hnormal, hnonnegative]
  · have hpositive := mul_pos (Real.exp_pos (2 * factor point))
      (surface.inducedMetric_pos data point.1 vector.1 hfirst)
    have hnonnegative := mul_nonneg (sq_nonneg (lapse point)) (sq_nonneg vector.2)
    nlinarith only [hpositive, hnonnegative]

theorem metricForm_isVonNBounded (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ) (point : S × ℝ) (hlapse : lapse point ≠ 0) :
    Bornology.IsVonNBounded ℝ {vector : Tangent point | metricForm surface data lapse factor point vector vector < 1} := by
  let identification := tangentSpaceCastModel model point
  let coordinateForm := (metricForm surface data lapse factor point).bilinearComp
    identification.symm.toContinuousLinearMap identification.symm.toContinuousLinearMap
  have hpositive (vector : SurfacePoint × ℝ) (hvector : vector ≠ 0) :
      0 < coordinateForm vector vector := by
    change 0 < metricForm surface data lapse factor point
      (identification.symm vector) (identification.symm vector)
    apply metricForm_pos surface data lapse factor point hlapse
    intro hzero
    apply hvector
    have h := congrArg identification hzero
    simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero] using h
  have hbounded := bilinearForm_isVonNBounded coordinateForm hpositive
  refine Bornology.IsVonNBounded.subset ?_
    (hbounded.image identification.symm.toContinuousLinearMap)
  intro vector hvector
  refine ⟨identification vector, ?_, identification.symm_apply_apply vector⟩
  change metricForm surface data lapse factor point vector vector < 1 at hvector
  change metricForm surface data lapse factor point
    (identification.symm (identification vector)) (identification.symm (identification vector)) < 1
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hvector

def normal (lapse : S × ℝ → ℝ) (point : S × ℝ) : Tangent point := (0, (lapse point)⁻¹)

theorem metricForm_normal (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ) (point : S × ℝ) (hlapse : lapse point ≠ 0) :
    metricForm surface data lapse factor point (normal lapse point) (normal lapse point) = 1 := by
  rw [metricForm_apply]
  simp only [normal, map_zero, ContinuousLinearMap.zero_apply, mul_zero, add_zero]
  field_simp [hlapse] <;> ring

theorem metricForm_normal_tangent (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ) (point : S × ℝ) (vector : SurfaceTangent point.1) :
    metricForm surface data lapse factor point (normal lapse point) (vector, 0) = 0 := by
  simp [metricForm_apply, normal]

theorem tensorForm_normal_tangent (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1) (point : S × ℝ) (hlapse : lapse point ≠ 0)
    (vector : SurfaceTangent point.1) :
    tensorForm surface data lapse factor coefficient normalCorrection field point (normal lapse point) (vector, 0) =
      surface.inducedMetric data point.1 (field point) vector := by
  rw [tensorForm_apply]
  simp only [normal, mul_zero, zero_mul, map_zero, ContinuousLinearMap.zero_apply, add_zero, zero_add]
  rw [mul_inv_cancel₀ hlapse, one_mul]

theorem tensorForm_normal (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1) (point : S × ℝ)
    (hlapse : lapse point ≠ 0) :
    tensorForm surface data lapse factor coefficient normalCorrection field point
      (normal lapse point) (normal lapse point) =
        coefficient point + normalCorrection point / lapse point := by
  rw [tensorForm_apply]
  simp only [normal, map_zero, ContinuousLinearMap.zero_apply, mul_zero, add_zero]
  field_simp [hlapse] <;> ring

theorem tensorForm_tangent (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1) (point : S × ℝ) (first second : SurfaceTangent point.1) :
    tensorForm surface data lapse factor coefficient normalCorrection field point (first, 0) (second, 0) =
      coefficient point * metricForm surface data lapse factor point (first, 0) (second, 0) := by
  rw [tensorForm_apply, metricForm_apply]
  simp only [mul_zero, zero_mul, zero_add, add_zero]
  ring

theorem leaf_component_smoothAt
    {field : (point : S × ℝ) → Tangent point} {point : S × ℝ}
    (hfield : ContMDiffAt model model.tangent ∞
      (fun other => TotalSpace.mk' (SurfacePoint × ℝ) other (field other)) point) :
    ContMDiffAt model (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint (E := SurfaceTangent) other.1 (field other).1) point := by
  have hproduct := (contMDiff_equivTangentBundleProd (I := 𝓡 2) (M := S)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).contMDiffAt.comp point hfield
  simpa +instances only [Function.comp_apply, equivTangentBundleProd] using!
    (contMDiffAt_fst.comp point hproduct)

theorem time_component_smoothAt
    {field : (point : S × ℝ) → Tangent point} {point : S × ℝ}
    (hfield : ContMDiffAt model model.tangent ∞
      (fun other => TotalSpace.mk' (SurfacePoint × ℝ) other (field other)) point) :
    ContMDiffAt model 𝓘(ℝ, ℝ) ∞ (fun other => (field other).2) point := by
  have hproduct := (contMDiff_equivTangentBundleProd (I := 𝓡 2) (M := S)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).contMDiffAt.comp point hfield
  have htime := contMDiffAt_snd.comp point hproduct
  simpa +instances only [Function.comp_apply, equivTangentBundleProd, trivializationAt_model_space_apply] using!
    (contMDiffAt_totalSpace_iff.mp htime).2

theorem metricForm_apply_smoothAt (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {lapse factor : S × ℝ → ℝ} {point : S × ℝ}
    (hlapse : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ lapse point)
    (hfactor : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ factor point)
    {first second : (point : S × ℝ) → Tangent point}
    (hfirst : ContMDiffAt model model.tangent ∞
      (fun other => TotalSpace.mk' (SurfacePoint × ℝ) other (first other)) point)
    (hsecond : ContMDiffAt model model.tangent ∞
      (fun other => TotalSpace.mk' (SurfacePoint × ℝ) other (second other)) point) :
    ContMDiffAt model 𝓘(ℝ, ℝ) ∞ (fun other => metricForm surface data lapse factor other (first other) (second other)) point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡 2) ∞ SurfacePoint (SurfaceTangent : S → Type _) :=
    ⟨surface.inducedMetric data, surface.inducedMetric_contMDiff data, fun _ _ _ => rfl⟩
  have hleaf : ContMDiffAt model 𝓘(ℝ, ℝ) ∞
      (fun other => surface.inducedMetric data other.1 (first other).1 (second other).1) point :=
    (leaf_component_smoothAt hfirst).inner_bundle (leaf_component_smoothAt hsecond)
  have hnormal := ((hlapse.pow 2).mul (time_component_smoothAt hfirst)).mul (time_component_smoothAt hsecond)
  have hexponential : ContMDiffAt model 𝓘(ℝ, ℝ) ∞
      (fun other => Real.exp (2 * factor other)) point := by
    simpa +instances only [Function.comp_apply, Pi.mul_apply] using!
      (Real.contDiff_exp.comp_contMDiffAt
        ((contMDiffAt_const : ContMDiffAt model 𝓘(ℝ, ℝ) ∞
          (fun _ : S × ℝ => (2 : ℝ)) point).mul hfactor))
  simpa +instances only [metricForm_apply, Pi.add_apply, Pi.mul_apply] using!
    hnormal.add (hexponential.mul hleaf)

theorem tensorForm_apply_smoothAt (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {lapse factor coefficient normalCorrection : S × ℝ → ℝ} {point : S × ℝ}
    (hlapse : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ lapse point)
    (hfactor : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ factor point)
    (hcoefficient : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ coefficient point)
    (hnormalCorrection : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ normalCorrection point)
    {field : (point : S × ℝ) → SurfaceTangent point.1}
    (hfield : ContMDiffAt model (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other.1 (field other)) point)
    {first second : (point : S × ℝ) → Tangent point}
    (hfirst : ContMDiffAt model model.tangent ∞
      (fun other => TotalSpace.mk' (SurfacePoint × ℝ) other (first other)) point)
    (hsecond : ContMDiffAt model model.tangent ∞
      (fun other => TotalSpace.mk' (SurfacePoint × ℝ) other (second other)) point) :
    ContMDiffAt model 𝓘(ℝ, ℝ) ∞
      (fun other => tensorForm surface data lapse factor coefficient normalCorrection field other
        (first other) (second other)) point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡 2) ∞ SurfacePoint (SurfaceTangent : S → Type _) :=
    ⟨surface.inducedMetric data, surface.inducedMetric_contMDiff data, fun _ _ _ => rfl⟩
  have hleaf : ContMDiffAt model 𝓘(ℝ, ℝ) ∞
      (fun other => surface.inducedMetric data other.1 (first other).1 (second other).1) point :=
    (leaf_component_smoothAt hfirst).inner_bundle (leaf_component_smoothAt hsecond)
  have hfieldFirst : ContMDiffAt model 𝓘(ℝ, ℝ) ∞
      (fun other => surface.inducedMetric data other.1 (field other) (first other).1) point :=
    hfield.inner_bundle (leaf_component_smoothAt hfirst)
  have hfieldSecond : ContMDiffAt model 𝓘(ℝ, ℝ) ∞
      (fun other => surface.inducedMetric data other.1 (field other) (second other).1) point :=
    hfield.inner_bundle (leaf_component_smoothAt hsecond)
  have hnormal := ((((hlapse.pow 2).mul hcoefficient).add (hlapse.mul hnormalCorrection)).mul
    (time_component_smoothAt hfirst)).mul (time_component_smoothAt hsecond)
  have hcrossFirst := (hlapse.mul (time_component_smoothAt hfirst)).mul hfieldSecond
  have hcrossSecond := (hlapse.mul (time_component_smoothAt hsecond)).mul hfieldFirst
  have hexponential : ContMDiffAt model 𝓘(ℝ, ℝ) ∞
      (fun other => Real.exp (2 * factor other)) point := by
    simpa +instances only [Function.comp_apply, Pi.mul_apply] using!
      (Real.contDiff_exp.comp_contMDiffAt
        ((contMDiffAt_const : ContMDiffAt model 𝓘(ℝ, ℝ) ∞
          (fun _ : S × ℝ => (2 : ℝ)) point).mul hfactor))
  simpa +instances only [tensorForm_apply, Pi.add_apply, Pi.mul_apply] using!
    ((hnormal.add hcrossFirst).add hcrossSecond).add ((hcoefficient.mul hexponential).mul hleaf)

theorem bilinearSection_smoothAt_of_smooth_evaluations
    {form : (point : S × ℝ) → Tangent point →L[ℝ] Tangent point →L[ℝ] ℝ}
    {point : S × ℝ}
    (heval : ∀ first second : (other : S × ℝ) → Tangent other,
      ContMDiffAt model model.tangent ∞
        (fun other => TotalSpace.mk' (SurfacePoint × ℝ) other (first other)) point →
      ContMDiffAt model model.tangent ∞
        (fun other => TotalSpace.mk' (SurfacePoint × ℝ) other (second other)) point →
      ContMDiffAt model 𝓘(ℝ, ℝ) ∞ (fun other => form other (first other) (second other)) point) :
    ContMDiffAt model (model.prod 𝓘(ℝ, (SurfacePoint × ℝ) →L[ℝ] (SurfacePoint × ℝ) →L[ℝ] ℝ)) ∞
      (fun other => TotalSpace.mk' ((SurfacePoint × ℝ) →L[ℝ] (SurfacePoint × ℝ) →L[ℝ] ℝ)
        other (form other)) point := by
  let trivialization := trivializationAt (SurfacePoint × ℝ) (Tangent : S × ℝ → Type _) point
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt _ _ _
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_bilinear_of_evaluations
  intro first second
  let firstField : (other : S × ℝ) → Tangent other := fun other => trivialization.symmL ℝ other first
  let secondField : (other : S × ℝ) → Tangent other := fun other => trivialization.symmL ℝ other second
  have hfirst : ContMDiffAt model model.tangent ∞
      (fun other => TotalSpace.mk' (SurfacePoint × ℝ) other (firstField other)) point := by
    apply (trivialization.contMDiffAt_section_iff (s := firstField) hpoint).mpr
    apply (contMDiffAt_const : ContMDiffAt model 𝓘(ℝ, SurfacePoint × ℝ) ∞
      (fun _ : S × ℝ => first) point).congr_of_eventuallyEq
    filter_upwards [trivialization.open_baseSet.mem_nhds hpoint] with other hother
    simp only [firstField, trivialization.symmL_apply hother,
      trivialization.apply_mk_symm hother, Prod.snd]
  have hsecond : ContMDiffAt model model.tangent ∞
      (fun other => TotalSpace.mk' (SurfacePoint × ℝ) other (secondField other)) point := by
    apply (trivialization.contMDiffAt_section_iff (s := secondField) hpoint).mpr
    apply (contMDiffAt_const : ContMDiffAt model 𝓘(ℝ, SurfacePoint × ℝ) ∞
      (fun _ : S × ℝ => second) point).congr_of_eventuallyEq
    filter_upwards [trivialization.open_baseSet.mem_nhds hpoint] with other hother
    simp only [secondField, trivialization.symmL_apply hother,
      trivialization.apply_mk_symm hother, Prod.snd]
  apply (heval firstField secondField hfirst hsecond).congr_of_eventuallyEq
  filter_upwards [trivialization.open_baseSet.mem_nhds hpoint] with other hother
  simpa +instances only [firstField, secondField, Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply,
    trivialization.symmL_apply hother] using!
    (inCoordinates_apply_eq₂ hother hother (by simp) :
      ContinuousLinearMap.inCoordinates (SurfacePoint × ℝ) (Tangent : S × ℝ → Type _)
        ((SurfacePoint × ℝ) →L[ℝ] ℝ) (fun x => Tangent x →L[ℝ] ℝ)
        point other point other (form other) first second = _)

theorem metricForm_smooth (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {lapse factor : S × ℝ → ℝ}
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor) :
    ContMDiff model (model.prod 𝓘(ℝ, (SurfacePoint × ℝ) →L[ℝ] (SurfacePoint × ℝ) →L[ℝ] ℝ)) ∞
      (fun other => TotalSpace.mk' ((SurfacePoint × ℝ) →L[ℝ] (SurfacePoint × ℝ) →L[ℝ] ℝ)
        other (metricForm surface data lapse factor other)) := by
  intro point
  apply bilinearSection_smoothAt_of_smooth_evaluations
  intro first second hfirst hsecond
  exact metricForm_apply_smoothAt surface data (hlapse point) (hfactor point) hfirst hsecond

theorem tensorForm_smooth (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {lapse factor coefficient normalCorrection : S × ℝ → ℝ}
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hnormalCorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ normalCorrection)
    {field : (point : S × ℝ) → SurfaceTangent point.1}
    (hfield : ContMDiff model (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other.1 (field other))) :
    ContMDiff model (model.prod 𝓘(ℝ, (SurfacePoint × ℝ) →L[ℝ] (SurfacePoint × ℝ) →L[ℝ] ℝ)) ∞
      (fun other => TotalSpace.mk' ((SurfacePoint × ℝ) →L[ℝ] (SurfacePoint × ℝ) →L[ℝ] ℝ)
        other (tensorForm surface data lapse factor coefficient normalCorrection field other)) := by
  intro point
  apply bilinearSection_smoothAt_of_smooth_evaluations
  intro first second hfirst hsecond
  exact tensorForm_apply_smoothAt surface data (hlapse point) (hfactor point)
    (hcoefficient point) (hnormalCorrection point) (hfield point) hfirst hsecond

def smoothMetric (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, lapse point ≠ 0) :
    ContMDiffRiemannianMetric model ∞ (SurfacePoint × ℝ) (Tangent : S × ℝ → Type _) where
  inner := metricForm surface data lapse factor
  symm := metricForm_symmetric surface data lapse factor
  pos point := metricForm_pos surface data lapse factor point (hpositive point)
  isVonNBounded point := metricForm_isVonNBounded surface data lapse factor point (hpositive point)
  contMDiff := metricForm_smooth surface data hlapse hfactor

end

end JSPPenrose.ProductCollar
