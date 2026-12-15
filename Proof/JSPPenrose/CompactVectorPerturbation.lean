module

public import JSPPenrose.BoundaryPushModel

/-!
A compactly supported smooth vector field gives a jointly smooth family
of Euclidean diffeomorphisms for a common interval of small parameters.
The family has the field as its initial velocity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactVectorPerturbation

noncomputable section

open Filter Set
open scoped Topology ContDiff NNReal

def map (vector : SpatialPoint → SpatialPoint) (parameter : ℝ) (point : SpatialPoint) :
    SpatialPoint := point + parameter • vector point

theorem map_zero (vector : SpatialPoint → SpatialPoint) (point : SpatialPoint) :
    map vector 0 point = point := by simp only [map, zero_smul, add_zero]

theorem map_eq_self_off (vector : SpatialPoint → SpatialPoint) (parameter : ℝ)
    {point : SpatialPoint} (hpoint : point ∉ tsupport vector) :
    map vector parameter point = point := by
  simp only [map, image_eq_zero_of_notMem_tsupport hpoint, smul_zero, add_zero]

theorem joint_contDiff {vector : SpatialPoint → SpatialPoint}
    (hvector : ContDiff ℝ ∞ vector) :
    ContDiff ℝ ∞ (fun pair : ℝ × SpatialPoint => map vector pair.1 pair.2) :=
  contDiff_snd.add (contDiff_fst.smul (hvector.comp contDiff_snd))

theorem hasDerivAt_zero (vector : SpatialPoint → SpatialPoint) (point : SpatialPoint) :
    HasDerivAt (fun parameter : ℝ => map vector parameter point) (vector point) 0 := by
  simpa +instances only [map, one_smul, id_eq] using
    ((hasDerivAt_id (0 : ℝ)).smul_const (vector point)).const_add point

private theorem displacement_lipschitz {vector : SpatialPoint → SpatialPoint}
    {constant : ℝ≥0} (hvector : LipschitzWith constant vector) (parameter : ℝ) :
    LipschitzWith (‖parameter‖₊ * constant) (fun point => parameter • vector point) := by
  apply LipschitzWith.of_dist_le_mul
  intro first second
  rw [dist_eq_norm, ← smul_sub, norm_smul]
  simpa only [NNReal.coe_mul, coe_nnNorm, dist_eq_norm, mul_assoc] using
    mul_le_mul_of_nonneg_left (hvector.dist_le_mul first second) (norm_nonneg parameter)

private theorem small_regular {vector : SpatialPoint → SpatialPoint}
    {constant : ℝ≥0} (hvector : LipschitzWith constant vector)
    (hsmooth : ContDiff ℝ ∞ vector) (parameter : ℝ)
    (hsmall : ‖parameter‖₊ * constant < 1) :
    IsHomeomorph (map vector parameter) ∧
      ∀ point, (fderiv ℝ (map vector parameter) point).IsInvertible := by
  have hdisplacement := displacement_lipschitz hvector parameter
  have hlipschitz : LipschitzWith (1 + ‖parameter‖₊ * constant) (map vector parameter) :=
    LipschitzWith.id.add hdisplacement
  have hantilipschitz : AntilipschitzWith (1 - ‖parameter‖₊ * constant)⁻¹
      (map vector parameter) := by
    have h := AntilipschitzWith.id.add_lipschitzWith hdisplacement (by simpa using hsmall)
    apply AntilipschitzWith.of_le_mul_dist
    intro first second
    simpa only [inv_one, id_eq, map] using h.le_mul_dist first second
  have hsurjective : Function.Surjective (map vector parameter) := by
    intro target
    let iteration : SpatialPoint → SpatialPoint := fun point => target - parameter • vector point
    have hiteration : LipschitzWith (‖parameter‖₊ * constant) iteration := by
      simpa only [zero_add] using (LipschitzWith.const target).sub hdisplacement
    have hcontract : ContractingWith (‖parameter‖₊ * constant) iteration := ⟨hsmall, hiteration⟩
    refine ⟨hcontract.fixedPoint iteration, ?_⟩
    have hfixed := hcontract.fixedPoint_isFixedPt
    change target - parameter • vector (hcontract.fixedPoint iteration) =
      hcontract.fixedPoint iteration at hfixed
    exact eq_sub_iff_add_eq.mp hfixed.symm
  refine ⟨?_, ?_⟩
  · apply isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    exact ⟨hlipschitz.continuous, (hantilipschitz.isClosedEmbedding hlipschitz.uniformContinuous).isClosedMap,
      hantilipschitz.injective, hsurjective⟩
  · intro point
    have hderivative := (hasFDerivAt_id point).add
      ((hsmooth.differentiable (by simp) point).hasFDerivAt.const_smul parameter)
    have hbound : ‖fderiv ℝ (map vector parameter) point -
        ContinuousLinearMap.id ℝ SpatialPoint‖₊ < 1 := by
      apply NNReal.coe_lt_coe.mp
      have hsmallReal : |parameter| * (constant : ℝ) < 1 := by
        simpa only [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one] using
          (NNReal.coe_lt_coe.mpr hsmall)
      have hformula : fderiv ℝ (map vector parameter) point =
          ContinuousLinearMap.id ℝ SpatialPoint + parameter • fderiv ℝ vector point :=
        hderivative.fderiv
      rw [hformula, add_sub_cancel_left]
      change ‖parameter • fderiv ℝ vector point‖ < 1
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hvector)
        (abs_nonneg parameter)).trans_lt hsmallReal
    let derivative := fderiv ℝ (map vector parameter) point
    have hinjective : Function.Injective derivative :=
      (AntilipschitzWith.id.add_sub_lipschitzWith
        (derivative - ContinuousLinearMap.id ℝ SpatialPoint).lipschitzWith
        (by simpa using hbound)).injective
    have hbijective : Function.Bijective derivative.toLinearMap :=
      ⟨hinjective, LinearMap.surjective_of_injective hinjective⟩
    exact ⟨(LinearEquiv.ofBijective derivative.toLinearMap hbijective).toContinuousLinearEquiv, rfl⟩

theorem exists_regular_interval {vector : SpatialPoint → SpatialPoint}
    (hsupport : HasCompactSupport vector) (hsmooth : ContDiff ℝ ∞ vector) :
    ∃ radius > (0 : ℝ), ∀ parameter : ℝ, |parameter| < radius →
      IsHomeomorph (map vector parameter) ∧
        ∀ point, (fderiv ℝ (map vector parameter) point).IsInvertible := by
  obtain ⟨constant, hconstant⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hsupport hsmooth (by simp)
  refine ⟨1 / (2 * (constant + 1 : ℝ)), by positivity, ?_⟩
  intro parameter hparameter
  apply small_regular hconstant hsmooth parameter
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

end

end JSPPenrose.CompactVectorPerturbation
