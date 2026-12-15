module

public import JSPPenrose.BoundaryGlobalExtension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.MetricSpace.Contracting

/-!
Smooth inward coordinate pushes on the Euclidean half-space. Small Lipschitz
perturbations of the identity are injective, and their values and derivatives
converge to the identity with explicit bounds.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryModel

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal

def inwardPush (bump : SpatialPoint → ℝ) (parameter : ℝ) (point : SpatialPoint) : SpatialPoint :=
  point + (parameter * bump point) • spatialDirection 0

theorem inwardPush_zero (bump : SpatialPoint → ℝ) (point : SpatialPoint) :
    inwardPush bump 0 point = point := by simp [inwardPush]

theorem inwardPush_of_zero (bump : SpatialPoint → ℝ) (parameter : ℝ) (point : SpatialPoint)
    (hzero : bump point = 0) : inwardPush bump parameter point = point := by
  simp [inwardPush, hzero]

theorem inwardPush_head (bump : SpatialPoint → ℝ) (parameter : ℝ) (point : SpatialPoint) :
    inwardPush bump parameter point 0 = point 0 + parameter * bump point := by
  simp [inwardPush, spatialDirection]

theorem inwardPush_tail (bump : SpatialPoint → ℝ) (parameter : ℝ) (point : SpatialPoint)
    (index : Fin 2) : inwardPush bump parameter point index.succ = point index.succ := by
  simp [inwardPush, spatialDirection]

theorem inwardPush_mem_range (bump : SpatialPoint → ℝ) (parameter : ℝ) (point : SpatialPoint)
    (hpoint : point ∈ range (𝓡∂ 3)) (hparameter : 0 ≤ parameter) (hbump : 0 ≤ bump point) :
    inwardPush bump parameter point ∈ range (𝓡∂ 3) := by
  rw [range_modelWithCornersEuclideanHalfSpace] at hpoint ⊢
  change 0 ≤ inwardPush bump parameter point 0
  rw [inwardPush_head]
  exact add_nonneg hpoint (mul_nonneg hparameter hbump)

theorem inwardPush_mem_interior (bump : SpatialPoint → ℝ) (parameter : ℝ) (point : SpatialPoint)
    (hpoint : point ∈ range (𝓡∂ 3)) (hparameter : 0 < parameter) (hbump : 0 < bump point) :
    inwardPush bump parameter point ∈ interior (range (𝓡∂ 3)) := by
  rw [range_modelWithCornersEuclideanHalfSpace] at hpoint
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  change 0 < inwardPush bump parameter point 0
  rw [inwardPush_head]
  exact add_pos_of_nonneg_of_pos hpoint (mul_pos hparameter hbump)

theorem inwardPush_preserves_interior (bump : SpatialPoint → ℝ) (parameter : ℝ) (point : SpatialPoint)
    (hpoint : point ∈ interior (range (𝓡∂ 3))) (hparameter : 0 ≤ parameter)
    (hbump : 0 ≤ bump point) :
    inwardPush bump parameter point ∈ interior (range (𝓡∂ 3)) := by
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at hpoint ⊢
  change 0 < inwardPush bump parameter point 0
  rw [inwardPush_head]
  exact add_pos_of_pos_of_nonneg hpoint (mul_nonneg hparameter hbump)

theorem inwardPush_sub_norm (bump : SpatialPoint → ℝ) (parameter : ℝ) (point : SpatialPoint) :
    ‖inwardPush bump parameter point - point‖ = |parameter| * |bump point| := by
  simp [inwardPush, norm_smul, spatialDirection]

theorem inwardPush_sub_norm_le (bump : SpatialPoint → ℝ) (parameter : ℝ) (point : SpatialPoint)
    (hbump : bump point ∈ Icc (0 : ℝ) 1) :
    ‖inwardPush bump parameter point - point‖ ≤ |parameter| := by
  rw [inwardPush_sub_norm, abs_of_nonneg hbump.1]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hbump.2 (abs_nonneg parameter)

theorem inwardPush_contDiff {bump : SpatialPoint → ℝ} (hbump : ContDiff ℝ ∞ bump)
    (parameter : ℝ) : ContDiff ℝ ∞ (inwardPush bump parameter) := by
  exact contDiff_id.add ((hbump.const_smul parameter).smul_const (spatialDirection 0))

theorem inwardPush_joint_contDiff {bump : SpatialPoint → ℝ} (hbump : ContDiff ℝ ∞ bump) :
    ContDiff ℝ ∞ (fun point : ℝ × SpatialPoint => inwardPush bump point.1 point.2) := by
  exact contDiff_snd.add ((contDiff_fst.mul (hbump.comp contDiff_snd)).smul_const (spatialDirection 0))

theorem inwardPush_hasFDerivAt {bump : SpatialPoint → ℝ} {point : SpatialPoint}
    (hbump : DifferentiableAt ℝ bump point) (parameter : ℝ) :
    HasFDerivAt (inwardPush bump parameter)
      (ContinuousLinearMap.id ℝ SpatialPoint +
        (parameter • fderiv ℝ bump point).smulRight (spatialDirection 0)) point := by
  exact (hasFDerivAt_id point).add
    ((hbump.hasFDerivAt.const_smul parameter).smul_const (spatialDirection 0))

theorem inwardPush_fderiv {bump : SpatialPoint → ℝ} {point : SpatialPoint}
    (hbump : DifferentiableAt ℝ bump point) (parameter : ℝ) :
    fderiv ℝ (inwardPush bump parameter) point = ContinuousLinearMap.id ℝ SpatialPoint +
      (parameter • fderiv ℝ bump point).smulRight (spatialDirection 0) :=
  (inwardPush_hasFDerivAt hbump parameter).fderiv

theorem inwardPush_perturbation_lipschitz {bump : SpatialPoint → ℝ} {constant : ℝ≥0}
    (hbump : LipschitzWith constant bump) (parameter : ℝ) :
    LipschitzWith (‖parameter‖₊ * constant)
      (fun point => (parameter * bump point) • spatialDirection 0) := by
  apply LipschitzWith.of_dist_le_mul
  intro first second
  have hdistance : dist ((parameter * bump first) • spatialDirection 0)
      ((parameter * bump second) • spatialDirection 0) = |parameter| * dist (bump first) (bump second) := by
    simp [dist_eq_norm, ← sub_smul, ← mul_sub, norm_smul, spatialDirection]
  rw [hdistance]
  simpa only [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, mul_assoc] using
    mul_le_mul_of_nonneg_left (hbump.dist_le_mul first second) (abs_nonneg parameter)

theorem inwardPush_lipschitz {bump : SpatialPoint → ℝ} {constant : ℝ≥0}
    (hbump : LipschitzWith constant bump) (parameter : ℝ) :
    LipschitzWith (1 + ‖parameter‖₊ * constant) (inwardPush bump parameter) :=
  LipschitzWith.id.add (inwardPush_perturbation_lipschitz hbump parameter)

theorem inwardPush_antilipschitz {bump : SpatialPoint → ℝ} {constant : ℝ≥0}
    (hbump : LipschitzWith constant bump) (parameter : ℝ)
    (hsmall : ‖parameter‖₊ * constant < 1) :
    AntilipschitzWith (1 - ‖parameter‖₊ * constant)⁻¹ (inwardPush bump parameter) := by
  have hcomparison := AntilipschitzWith.id.add_lipschitzWith
    (inwardPush_perturbation_lipschitz hbump parameter) (by simpa using hsmall)
  apply AntilipschitzWith.of_le_mul_dist
  intro first second
  simpa +instances only [inv_one, id_eq, inwardPush] using hcomparison.le_mul_dist first second

theorem inwardPush_injective {bump : SpatialPoint → ℝ} {constant : ℝ≥0}
    (hbump : LipschitzWith constant bump) (parameter : ℝ)
    (hsmall : ‖parameter‖₊ * constant < 1) : Function.Injective (inwardPush bump parameter) := by
  exact (inwardPush_antilipschitz hbump parameter hsmall).injective

theorem inwardPush_isClosedEmbedding {bump : SpatialPoint → ℝ} {constant : ℝ≥0}
    (hbump : LipschitzWith constant bump) (parameter : ℝ)
    (hsmall : ‖parameter‖₊ * constant < 1) :
    Topology.IsClosedEmbedding (inwardPush bump parameter) :=
  (inwardPush_antilipschitz hbump parameter hsmall).isClosedEmbedding
    (inwardPush_lipschitz hbump parameter).uniformContinuous

theorem inwardPush_surjective {bump : SpatialPoint → ℝ} {constant : ℝ≥0}
    (hbump : LipschitzWith constant bump) (parameter : ℝ)
    (hsmall : ‖parameter‖₊ * constant < 1) : Function.Surjective (inwardPush bump parameter) := by
  intro target
  let displacement := fun point => (parameter * bump point) • spatialDirection 0
  let iteration := fun point => target - displacement point
  have hiteration : LipschitzWith (‖parameter‖₊ * constant) iteration := by
    simpa only [zero_add] using
      (LipschitzWith.const target).sub (inwardPush_perturbation_lipschitz hbump parameter)
  have hcontract : ContractingWith (‖parameter‖₊ * constant) iteration := ⟨hsmall, hiteration⟩
  refine ⟨hcontract.fixedPoint iteration, ?_⟩
  have hfixed := hcontract.fixedPoint_isFixedPt
  change target - displacement (hcontract.fixedPoint iteration) = hcontract.fixedPoint iteration at hfixed
  change hcontract.fixedPoint iteration + displacement (hcontract.fixedPoint iteration) = target
  exact (eq_sub_iff_add_eq.mp hfixed.symm)

theorem inwardPush_isHomeomorph {bump : SpatialPoint → ℝ} {constant : ℝ≥0}
    (hbump : LipschitzWith constant bump) (parameter : ℝ)
    (hsmall : ‖parameter‖₊ * constant < 1) : IsHomeomorph (inwardPush bump parameter) := by
  apply isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
  exact ⟨(inwardPush_lipschitz hbump parameter).continuous,
    (inwardPush_isClosedEmbedding hbump parameter hsmall).isClosedMap,
    inwardPush_injective hbump parameter hsmall, inwardPush_surjective hbump parameter hsmall⟩

theorem inwardPush_fderiv_sub_norm_le {bump : SpatialPoint → ℝ} {constant : ℝ≥0}
    (hbump : LipschitzWith constant bump) {point : SpatialPoint}
    (hdifferentiable : DifferentiableAt ℝ bump point) (parameter : ℝ) :
    ‖fderiv ℝ (inwardPush bump parameter) point - ContinuousLinearMap.id ℝ SpatialPoint‖ ≤
      |parameter| * constant := by
  rw [inwardPush_fderiv hdifferentiable, add_sub_cancel_left,
    ContinuousLinearMap.norm_smulRight_apply, norm_smul]
  have hdirection : ‖spatialDirection 0‖ = 1 := by simp [spatialDirection]
  rw [hdirection, mul_one, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hbump)
    (abs_nonneg parameter)

theorem inwardPush_fderiv_isInvertible {bump : SpatialPoint → ℝ} {constant : ℝ≥0}
    (hbump : LipschitzWith constant bump) {point : SpatialPoint}
    (hdifferentiable : DifferentiableAt ℝ bump point) (parameter : ℝ)
    (hsmall : ‖parameter‖₊ * constant < 1) :
    (fderiv ℝ (inwardPush bump parameter) point).IsInvertible := by
  let derivative := fderiv ℝ (inwardPush bump parameter) point
  have hbound : ‖derivative - ContinuousLinearMap.id ℝ SpatialPoint‖₊ < 1 := by
    apply NNReal.coe_lt_coe.mp
    have hsmallReal : |parameter| * (constant : ℝ) < 1 := by
      simpa only [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one] using
        (NNReal.coe_lt_coe.mpr hsmall)
    exact (inwardPush_fderiv_sub_norm_le hbump hdifferentiable parameter).trans_lt hsmallReal
  have hinjective : Function.Injective derivative :=
    (AntilipschitzWith.id.add_sub_lipschitzWith
      (derivative - ContinuousLinearMap.id ℝ SpatialPoint).lipschitzWith
      (by simpa using hbound)).injective
  have hbijective : Function.Bijective derivative.toLinearMap :=
    ⟨hinjective, LinearMap.surjective_of_injective hinjective⟩
  exact ⟨(LinearEquiv.ofBijective derivative.toLinearMap hbijective).toContinuousLinearEquiv, rfl⟩

theorem exists_inwardPush_regular_interval {bump : SpatialPoint → ℝ}
    (hsupport : HasCompactSupport bump) (hbump : ContDiff ℝ ∞ bump) :
    ∃ radius > (0 : ℝ), ∀ parameter : ℝ, |parameter| < radius →
      IsHomeomorph (inwardPush bump parameter) ∧
        ∀ point : SpatialPoint, (fderiv ℝ (inwardPush bump parameter) point).IsInvertible := by
  obtain ⟨constant, hconstant⟩ := hbump.lipschitzWith_of_hasCompactSupport hsupport (by simp)
  refine ⟨1 / (2 * (constant + 1 : ℝ)), by positivity, ?_⟩
  intro parameter hparameter
  have hsmall : ‖parameter‖₊ * constant < 1 := by
    apply NNReal.coe_lt_coe.mp
    simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
    have hpositive : 0 < (constant : ℝ) + 1 := by positivity
    calc
      |parameter| * constant ≤ |parameter| * (constant + 1 : ℝ) := by
        gcongr
        exact le_add_of_nonneg_right zero_le_one
      _ < (1 / (2 * (constant + 1 : ℝ))) * (constant + 1 : ℝ) :=
        mul_lt_mul_of_pos_right hparameter hpositive
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  exact ⟨inwardPush_isHomeomorph hconstant parameter hsmall, fun point =>
    inwardPush_fderiv_isInvertible hconstant (hbump.differentiable (by simp) point) parameter hsmall⟩

theorem exists_inwardPush_injective_interval {bump : SpatialPoint → ℝ}
    (hsupport : HasCompactSupport bump) (hbump : ContDiff ℝ ∞ bump) :
    ∃ radius > (0 : ℝ), ∀ parameter : ℝ, |parameter| < radius →
      Function.Injective (inwardPush bump parameter) := by
  obtain ⟨radius, hradius, hregular⟩ := exists_inwardPush_regular_interval hsupport hbump
  exact ⟨radius, hradius, fun parameter hparameter => (hregular parameter hparameter).1.injective⟩

end

end JSPPenrose.BoundaryModel
