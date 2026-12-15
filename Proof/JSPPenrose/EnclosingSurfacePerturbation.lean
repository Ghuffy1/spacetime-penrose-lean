module

public import JSPPenrose.FiniteSurfaceRegularization
public import JSPPenrose.CollarScalarExtension
public import JSPPenrose.AmbientRegularLevelPersistence
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Fintype.BigOperators

/-!
A fixed finite collection of actual surface-chart perturbations extends
through an actual collar. A small negative bias makes the perturbed
ambient sublevel enclose the original sublevel. Both the ambient zero
level and its restriction to the surface are regular.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceAffineCutoff

noncomputable section

open Bundle Filter Function Manifold Set
open scoped BigOperators Classical ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

def collarPerturbation {surface : EmbeddedSurface M S}
    (extension : CollarScalarExtension surface) (patch : ι → ChartCore (S := S))
    (function : M → ℝ) (bias : ℝ) (parameters : ι → SpatialPoint) : M → ℝ :=
  fun point => function point +
    extension.extend (finiteCorrection Finset.univ patch parameters) point -
      bias * extension.cutoff point

theorem collarPerturbation_smooth {surface : EmbeddedSurface M S}
    (extension : CollarScalarExtension surface) (patch : ι → ChartCore (S := S))
    {function : M → ℝ} (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (bias : ℝ) (parameters : ι → SpatialPoint) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (collarPerturbation extension patch function bias parameters) :=
  (hfunction.add (extension.extend_smooth (finiteCorrection_smooth Finset.univ patch parameters))).sub
    (contMDiff_const.mul extension.cutoff_smooth)

theorem collarPerturbation_restriction {surface : EmbeddedSurface M S}
    (extension : CollarScalarExtension surface) (patch : ι → ChartCore (S := S))
    (function : M → ℝ) (bias : ℝ) (parameters : ι → SpatialPoint) :
    (collarPerturbation extension patch function bias parameters) ∘ surface.map =
      fun point => (function (surface.map point) - bias) +
        finiteCorrection Finset.univ patch parameters point := by
  funext point
  simp only [Function.comp_apply, collarPerturbation, extension.extend_zero_slice,
    extension.cutoff_one, mul_one]
  ring

theorem collarPerturbation_eq_of_notMem_support {surface : EmbeddedSurface M S}
    (extension : CollarScalarExtension surface) (patch : ι → ChartCore (S := S))
    (function : M → ℝ) (bias : ℝ) (parameters : ι → SpatialPoint) {point : M}
    (hpoint : point ∉ tsupport extension.cutoff) :
    collarPerturbation extension patch function bias parameters point = function point := by
  have hzero := image_eq_zero_of_notMem_tsupport hpoint
  simp only [collarPerturbation, CollarScalarExtension.extend, hzero, zero_mul,
    mul_zero, add_zero, sub_zero]

theorem finiteCorrection_joint_continuous (patch : ι → ChartCore (S := S)) :
    Continuous (fun pair : (ι → SpatialPoint) × S =>
      finiteCorrection Finset.univ patch pair.1 pair.2) := by
  have hidentity : (fun pair : (ι → SpatialPoint) × S =>
      finiteCorrection Finset.univ patch pair.1 pair.2) =
      fun pair => ∑ index : ι, ∑ coordinate : Fin 3,
        pair.1 index coordinate * affineDirections (patch index).center
          (patch index).cutoff coordinate pair.2 := by
    funext pair
    simp only [finiteCorrection, coordinateAffine_eq_sum]
  rw [hidentity]
  apply continuous_finsetSum
  intro index _
  apply continuous_finsetSum
  intro coordinate _
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) coordinate).comp
    ((continuous_apply index).comp continuous_fst)).mul
      (((affineDirections_smooth (patch index).center (patch index).cutoff_smooth
        (patch index).cutoff_support coordinate).continuous).comp continuous_snd)

theorem eventually_small_finiteCorrection (patch : ι → ChartCore (S := S))
    {size : ℝ} (hsize : 0 < size) :
    ∀ᶠ parameters : ι → SpatialPoint in 𝓝 0, ∀ point,
      |finiteCorrection Finset.univ patch parameters point| < size := by
  have hnear : ∀ᶠ parameters : ι → SpatialPoint in 𝓝 0, ∀ point ∈ (univ : Set S),
      |finiteCorrection Finset.univ patch parameters point| < size := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro point _
    have hzero : finiteCorrection Finset.univ patch (0 : ι → SpatialPoint) point = 0 := by
      simp [finiteCorrection, coordinateAffine_eq_sum]
    have hvalue : |finiteCorrection Finset.univ patch (0 : ι → SpatialPoint) point| < size := by
      simpa only [hzero, abs_zero] using hsize
    have hcontinuous : ContinuousAt
        (fun pair : (ι → SpatialPoint) × S =>
          |finiteCorrection Finset.univ patch pair.1 pair.2|)
        ((0 : ι → SpatialPoint), point) :=
      (finiteCorrection_joint_continuous patch).abs.continuousAt
    exact hcontinuous.eventually (isOpen_Iio.mem_nhds hvalue)
  filter_upwards [hnear] with parameters hparameters
  exact fun point => hparameters point (mem_univ point)

theorem exists_small_enclosing_regular_perturbation
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (extension : CollarScalarExtension surface) (patch : ι → ChartCore (S := S))
    (hcover : (univ : Set S) ⊆ ⋃ index : ι, (patch index).core)
    {function : M → ℝ} (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)
    (hinterior : ∀ point, function point = 0 → (𝓡∂ 3).IsInteriorPoint point)
    {size : ℝ} (hsize : 0 < size) :
    ∃ bias : ℝ, ∃ parameters : ι → SpatialPoint,
      0 < bias ∧ bias < size ∧ ‖parameters‖ < size ∧
      (∀ point, collarPerturbation extension patch function bias parameters point ≤ function point) ∧
      (∀ point, |collarPerturbation extension patch function bias parameters point - function point| < size) ∧
      (∀ point, collarPerturbation extension patch function bias parameters point = 0 →
        mvfderiv (I := 𝓡∂ 3) (collarPerturbation extension patch function bias parameters) point ≠ 0) ∧
      (∀ point, collarPerturbation extension patch function bias parameters (surface.map point) = 0 →
        mvfderiv (I := 𝓡 2)
          ((collarPerturbation extension patch function bias parameters) ∘ surface.map) point ≠ 0) ∧
      (∀ point, collarPerturbation extension patch function bias parameters point = 0 →
        (𝓡∂ 3).IsInteriorPoint point) := by
  classical
  let compactSupport := tsupport extension.cutoff
  have hcompact : IsCompact compactSupport := extension.cutoff_compact
  have hbiasMap : Continuous (fun bias : ℝ => (fun _ : Unit => -bias)) := by
    exact continuous_pi (fun _ => continuous_neg)
  have hbiasNear : ∀ᶠ bias : ℝ in 𝓝 0, ∀ point ∈ compactSupport,
      function point - bias * extension.cutoff point = 0 →
        mvfderiv (I := 𝓡∂ 3) (fun other => function other - bias * extension.cutoff other) point ≠ 0 := by
    have hnear := data.eventually_regular_finiteScalarPerturbation hfunction
      (fun _ : Unit => extension.cutoff_smooth) hcompact (fun point _ => hregular point)
    have hmap : Tendsto (fun bias : ℝ => (fun _ : Unit => -bias)) (𝓝 0) (𝓝 0) := by
      have hzero : (fun _ : Unit => -(0 : ℝ)) = (0 : Unit → ℝ) := by
        funext index
        exact neg_zero
      simpa only [hzero] using (hbiasMap.continuousAt (x := 0)).tendsto
    have hpull := hmap.eventually hnear
    filter_upwards [hpull] with bias hbias
    have hidentity : SmoothInitialData.finiteScalarPerturbation function
        (fun _ : Unit => extension.cutoff) (fun _ : Unit => -bias) =
        (fun other => function other - bias * extension.cutoff other) := by
      funext other
      simp only [SmoothInitialData.finiteScalarPerturbation, Fintype.sum_unique,
        neg_mul, sub_eq_add_neg]
    simpa only [hidentity] using hbias
  obtain ⟨radius, hradius, hball⟩ := Metric.eventually_nhds_iff.mp hbiasNear
  let bias := min (size / 4) (radius / 2)
  have hbias : 0 < bias := lt_min (by positivity) (by positivity)
  have hbiasRadius : bias < radius := (min_le_right _ _).trans_lt (by linarith)
  have hbiasSize : 2 * bias < size := by
    have h := min_le_left (size / 4) (radius / 2)
    dsimp only [bias] at *
    linarith
  let base : M → ℝ := fun point => function point - bias * extension.cutoff point
  have hbaseSmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ base :=
    hfunction.sub (contMDiff_const.mul extension.cutoff_smooth)
  have hbaseRegular : ∀ point ∈ compactSupport, base point = 0 →
      mvfderiv (I := 𝓡∂ 3) base point ≠ 0 :=
    hball (y := bias) (by simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_pos hbias] using hbiasRadius)
  let directions : (ι × Fin 3) → M → ℝ := fun index =>
    extension.extend (affineDirections (patch index.1).center (patch index.1).cutoff index.2)
  have hdirections : ∀ index, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (directions index) :=
    fun index => extension.extend_smooth (affineDirections_smooth (patch index.1).center
      (patch index.1).cutoff_smooth (patch index.1).cutoff_support index.2)
  let coefficientMap : (ι → SpatialPoint) → (ι × Fin 3) → ℝ :=
    fun parameters index => parameters index.1 index.2
  have hcoefficientMap : Continuous coefficientMap := by
    apply continuous_pi
    intro index
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) index.2).comp
      (continuous_apply index.1)
  have hambientIdentity (parameters : ι → SpatialPoint) :
      SmoothInitialData.finiteScalarPerturbation base directions (coefficientMap parameters) =
        collarPerturbation extension patch function bias parameters := by
    funext point
    have hsum : (∑ index : ι × Fin 3, coefficientMap parameters index * directions index point) =
        extension.extend (finiteCorrection Finset.univ patch parameters) point := by
      simp only [Fintype.sum_prod_type, coefficientMap, directions,
        CollarScalarExtension.extend, finiteCorrection, coordinateAffine_eq_sum,
        Finset.mul_sum, mul_left_comm (extension.cutoff point)]
    simp only [SmoothInitialData.finiteScalarPerturbation, hsum, base, collarPerturbation]
    ring
  have hambientNear : ∀ᶠ parameters : ι → SpatialPoint in 𝓝 0, ∀ point ∈ compactSupport,
      collarPerturbation extension patch function bias parameters point = 0 →
        mvfderiv (I := 𝓡∂ 3) (collarPerturbation extension patch function bias parameters) point ≠ 0 := by
    have hnear := data.eventually_regular_finiteScalarPerturbation hbaseSmooth hdirections
      hcompact hbaseRegular
    have hmap : Tendsto coefficientMap (𝓝 0) (𝓝 0) := by
      have hzero : coefficientMap 0 = (0 : (ι × Fin 3) → ℝ) := by
        funext index
        simp only [coefficientMap, Pi.zero_apply, PiLp.zero_apply]
      simpa only [hzero] using (hcoefficientMap.continuousAt (x := 0)).tendsto
    have hpull := hmap.eventually hnear
    filter_upwards [hpull] with parameters hparameters
    simpa only [hambientIdentity] using hparameters
  have hsmallNear := eventually_small_finiteCorrection patch hbias
  obtain ⟨parameterRadius, hparameterRadius, hparameterBall⟩ :=
    Metric.eventually_nhds_iff.mp (hambientNear.and hsmallNear)
  let parameterSize := min size parameterRadius
  have hparameterSize : 0 < parameterSize := lt_min hsize hparameterRadius
  let restrictedBase : S → ℝ := fun point => function (surface.map point) - bias
  have hrestrictedBase : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ restrictedBase :=
    (hfunction.comp surface.smoothEmbedding.contMDiff).sub contMDiff_const
  obtain ⟨parameters, hparameters, hsurfaceRegular, _⟩ :=
    exists_finite_regular_correction (threshold := 0) surface data Finset.univ patch hrestrictedBase
      isCompact_empty (by simp) isCompact_empty (by simp) hparameterSize
  have hparametersNorm : ‖parameters‖ < parameterSize :=
    (pi_norm_lt_iff hparameterSize).mpr (fun index => hparameters index (Finset.mem_univ index))
  obtain ⟨hambient, hsmall⟩ := hparameterBall (y := parameters) (by
    rw [dist_zero_right]
    exact hparametersNorm.trans_le (min_le_right _ _))
  have hcorrectionNonpositive (point : M) :
      collarPerturbation extension patch function bias parameters point - function point ≤ 0 := by
    have hvalue := (abs_lt.mp (hsmall (extension.collar.symm point).2)).2
    have hproduct := mul_nonpos_of_nonneg_of_nonpos
      (extension.cutoff_nonnegative point) (sub_nonpos.mpr hvalue.le)
    simpa only [collarPerturbation, CollarScalarExtension.extend] using
      (show function point + extension.cutoff point *
          finiteCorrection Finset.univ patch parameters (extension.collar.symm point).2 -
          bias * extension.cutoff point - function point ≤ 0 from by nlinarith only [hproduct])
  refine ⟨bias, parameters, hbias, (by linarith),
    hparametersNorm.trans_le (min_le_left _ _), ?_, ?_, ?_, ?_, ?_⟩
  · intro point
    linarith only [hcorrectionNonpositive point]
  · intro point
    have hvalue := extension.extend_norm_le (finiteCorrection Finset.univ patch parameters)
      hbias.le (fun other => (hsmall other).le) point
    have hbiasTerm : |bias * extension.cutoff point| ≤ bias := by
      rw [abs_mul, abs_of_pos hbias, abs_of_nonneg (extension.cutoff_nonnegative point)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (extension.cutoff_le_one point) hbias.le
    have hidentity : collarPerturbation extension patch function bias parameters point - function point =
        extension.extend (finiteCorrection Finset.univ patch parameters) point -
          bias * extension.cutoff point := by
      dsimp only [collarPerturbation]
      ring
    rw [hidentity]
    exact (abs_sub _ _).trans_lt ((add_le_add hvalue hbiasTerm).trans_lt (by linarith))
  · intro point hzero
    by_cases hpoint : point ∈ compactSupport
    · exact hambient point hpoint hzero
    · have hgerm : collarPerturbation extension patch function bias parameters =ᶠ[𝓝 point] function := by
        filter_upwards [(isClosed_tsupport extension.cutoff).isOpen_compl.mem_nhds hpoint] with other hother
        exact collarPerturbation_eq_of_notMem_support extension patch function bias parameters hother
      have hderivative : mvfderiv (I := 𝓡∂ 3)
          (collarPerturbation extension patch function bias parameters) point =
          mvfderiv (I := 𝓡∂ 3) function point := hgerm.mfderiv_eq
      rw [hderivative]
      exact hregular point (hgerm.self_of_nhds.symm.trans hzero)
  · intro point hzero
    have hrestriction := collarPerturbation_restriction extension patch function bias parameters
    have hzeroRestriction : restrictedBase point + finiteCorrection Finset.univ patch parameters point = 0 := by
      have hpoint := congrArg (fun function : S → ℝ => function point) hrestriction
      exact hpoint.symm.trans hzero
    rw [hrestriction]
    apply hsurfaceRegular point ?_ hzeroRestriction
    right
    obtain ⟨index, hpoint⟩ := mem_iUnion.mp (hcover (mem_univ point))
    exact mem_iUnion₂.mpr ⟨index, Finset.mem_univ index, hpoint⟩
  · intro point hzero
    by_cases hpoint : point ∈ compactSupport
    · exact extension.interior_target (extension.cutoff_support hpoint)
    · exact hinterior point ((collarPerturbation_eq_of_notMem_support
        extension patch function bias parameters hpoint).symm.trans hzero)

end

end JSPPenrose.SurfaceAffineCutoff
