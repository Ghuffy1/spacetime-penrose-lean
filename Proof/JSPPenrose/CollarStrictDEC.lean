module

public import JSPPenrose.NullEnergyMargin
public import Mathlib.Analysis.Real.Sqrt

/-!
The two quantitative dominant-energy estimates used by the collar construction.
The normal and tangential constraint estimates are explicit hypotheses. The
intrinsic corollaries use the momentum covector of the actual initial data.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace CollarConstraint

theorem normal_norm_excess_le (normal tangentialSquared : ℝ)
    (hnormal : normal < 0) (htangential : 0 ≤ tangentialSquared) :
    Real.sqrt (normal ^ 2 + tangentialSquared) + normal ≤
      tangentialSquared / (2 * |normal|) := by
  let remainder := tangentialSquared / (2 * |normal|)
  have habs : 0 < |normal| := abs_pos.mpr (ne_of_lt hnormal)
  have hdenominator : 0 < 2 * |normal| := mul_pos (by norm_num) habs
  have hremainder : 0 ≤ remainder := div_nonneg htangential hdenominator.le
  have hproduct : remainder * (2 * |normal|) = tangentialSquared := by
    dsimp only [remainder]
    exact div_mul_cancel₀ _ (ne_of_gt hdenominator)
  have hsquare : normal ^ 2 + tangentialSquared ≤ (|normal| + remainder) ^ 2 := by
    nlinarith only [hproduct, sq_abs normal, sq_nonneg remainder]
  have hroot : Real.sqrt (normal ^ 2 + tangentialSquared) ≤ |normal| + remainder :=
    Real.sqrt_le_iff.mpr ⟨add_nonneg (abs_nonneg normal) hremainder, hsquare⟩
  have hcancel : |normal| + normal = 0 := by
    rw [abs_of_neg hnormal]
    ring
  change Real.sqrt (normal ^ 2 + tangentialSquared) + normal ≤ remainder
  linarith only [hroot, hcancel]

theorem first_interval_energy_margin (energy normal tangentialSquared gap : ℝ)
    (htangential : 0 ≤ tangentialSquared)
    (hnull : gap / 2 ≤ energy + normal) (hnormal : normal < 0)
    (htangentialSmall : tangentialSquared / (2 * |normal|) < gap / 4) :
    gap / 4 < energy - Real.sqrt (normal ^ 2 + tangentialSquared) := by
  have hexcess := normal_norm_excess_le normal tangentialSquared hnormal htangential
  have hsmall := hexcess.trans_lt htangentialSmall
  linarith only [hnull, hsmall]

theorem second_interval_energy_margin (energy normal gap : ℝ)
    (hgap : 0 ≤ gap) (hnull : gap / 2 ≤ energy + normal)
    (hnormal : normal ≤ gap / 8) :
    gap / 4 ≤ energy - Real.sqrt (normal ^ 2) := by
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total normal 0 with hnonpositive | hnonnegative
  · rw [abs_of_nonpos hnonpositive]
    linarith only [hgap, hnull]
  · rw [abs_of_nonneg hnonnegative]
    linarith only [hnull, hnormal]

theorem covector_norm_sq_eq_normal_add_tangential
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (momentum : V →L[ℝ] ℝ) (normal : V)
    (hunit : ‖normal‖ = 1) :
    ‖momentum‖ ^ 2 = (momentum normal) ^ 2 +
      ‖(InnerProductSpace.toDual ℝ V).symm momentum - (momentum normal) • normal‖ ^ 2 := by
  have hdual : ‖(InnerProductSpace.toDual ℝ V).symm momentum‖ = ‖momentum‖ :=
    (InnerProductSpace.toDual ℝ V).symm.norm_map momentum
  have hexpansion := norm_sub_sq_real ((InnerProductSpace.toDual ℝ V).symm momentum)
    ((momentum normal) • normal)
  simp only [real_inner_smul_right, InnerProductSpace.toDual_symm_apply,
    norm_smul, Real.norm_eq_abs, hunit, mul_one, sq_abs, hdual] at hexpansion
  rw [momentum.map_smul, smul_eq_mul] at hexpansion
  nlinarith only [hexpansion]

theorem covector_tangential_part_orthogonal
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (momentum : V →L[ℝ] ℝ) (normal : V)
    (hunit : ‖normal‖ = 1) :
    inner ℝ ((InnerProductSpace.toDual ℝ V).symm momentum -
      (momentum normal) • normal) normal = 0 := by
  simp only [inner_sub_left, InnerProductSpace.toDual_symm_apply,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hunit, one_pow, mul_one, sub_self]

end CollarConstraint

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def tangentialMomentumNormSq (data : SmoothInitialData M) (point : M)
    (normal : SpatialTangent point) : ℝ :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  ‖(InnerProductSpace.toDual ℝ (SpatialTangent point)).symm (data.momentumCovector point) -
    (data.momentumCovector point normal) • normal‖ ^ 2

theorem tangentialMomentumNormSq_nonneg (data : SmoothInitialData M) (point : M)
    (normal : SpatialTangent point) :
    0 ≤ data.tangentialMomentumNormSq point normal := by
  unfold tangentialMomentumNormSq
  exact sq_nonneg _

theorem momentumNormSq_eq_normal_add_tangential (data : SmoothInitialData M) (point : M)
    (normal : SpatialTangent point) (hunit : data.tangentNorm point normal = 1) :
    data.intrinsicMomentumNormSq point = (data.momentumCovector point normal) ^ 2 +
      data.tangentialMomentumNormSq point normal := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  have hnorm : ‖normal‖ = 1 := by
    rwa [data.tangentNorm_eq_bundle_norm] at hunit
  change ‖data.momentumCovector point‖ ^ 2 = (data.momentumCovector point normal) ^ 2 +
    ‖(InnerProductSpace.toDual ℝ (SpatialTangent point)).symm (data.momentumCovector point) -
      (data.momentumCovector point normal) • normal‖ ^ 2
  exact CollarConstraint.covector_norm_sq_eq_normal_add_tangential
    (data.momentumCovector point) normal hnorm

theorem strict_dominant_energy_of_negative_normal_momentum
    (data : SmoothInitialData M) (point : M) (normal : SpatialTangent point) (gap : ℝ)
    (hunit : data.tangentNorm point normal = 1) (hgap : 0 < gap)
    (hnull : gap / 2 ≤ data.intrinsicEnergyDensity point + data.momentumCovector point normal)
    (hnormal : data.momentumCovector point normal < 0)
    (htangential : data.tangentialMomentumNormSq point normal /
      (2 * |data.momentumCovector point normal|) < gap / 4) :
    Real.sqrt (data.intrinsicMomentumNormSq point) < data.intrinsicEnergyDensity point := by
  have hmargin := CollarConstraint.first_interval_energy_margin
    (data.intrinsicEnergyDensity point) (data.momentumCovector point normal)
    (data.tangentialMomentumNormSq point normal) gap
    (data.tangentialMomentumNormSq_nonneg point normal) hnull hnormal htangential
  rw [← data.momentumNormSq_eq_normal_add_tangential point normal hunit] at hmargin
  linarith only [hgap, hmargin]

theorem strict_dominant_energy_of_zero_tangential_momentum
    (data : SmoothInitialData M) (point : M) (normal : SpatialTangent point) (gap : ℝ)
    (hunit : data.tangentNorm point normal = 1) (hgap : 0 < gap)
    (hnull : gap / 2 ≤ data.intrinsicEnergyDensity point + data.momentumCovector point normal)
    (hnormal : data.momentumCovector point normal ≤ gap / 8)
    (htangential : data.tangentialMomentumNormSq point normal = 0) :
    Real.sqrt (data.intrinsicMomentumNormSq point) < data.intrinsicEnergyDensity point := by
  have hdecomposition := data.momentumNormSq_eq_normal_add_tangential point normal hunit
  rw [htangential, add_zero] at hdecomposition
  have hmargin := CollarConstraint.second_interval_energy_margin
    (data.intrinsicEnergyDensity point) (data.momentumCovector point normal) gap
    hgap.le hnull hnormal
  rw [← hdecomposition] at hmargin
  linarith only [hgap, hmargin]

end SmoothInitialData

end

end JSPPenrose
