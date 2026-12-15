module

public import JSPPenrose.ConstantTraceCompactDEC
public import JSPPenrose.IntegrableConstraints

/-!
The actual dominant-energy margin bounds every unit normal contraction
of the momentum covector. Compact strict margins persist uniformly
under the signed constant-trace shifts used in trapped-surface searches.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem abs_momentumCovector_apply_le (data : SmoothInitialData M)
    (point : M) (vector : SpatialTangent point) :
    |data.momentumCovector point vector| ≤
      Real.sqrt (data.intrinsicMomentumNormSq point) * data.tangentNorm point vector := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  have hnorm : Real.sqrt (data.intrinsicMomentumNormSq point) =
      ‖data.momentumCovector point‖ := by
    change Real.sqrt (‖data.momentumCovector point‖ ^ 2) = ‖data.momentumCovector point‖
    exact Real.sqrt_sq (ContinuousLinearMap.opNorm_nonneg (data.momentumCovector point))
  rw [hnorm, data.tangentNorm_eq_bundle_norm]
  simpa only [Real.norm_eq_abs] using (data.momentumCovector point).le_opNorm vector

theorem null_energy_ge_margin (data : SmoothInitialData M)
    (point : M) (vector : SpatialTangent point) (margin : ℝ)
    (hunit : data.tangentNorm point vector ≤ 1)
    (hmargin : Real.sqrt (data.intrinsicMomentumNormSq point) + margin ≤
      data.intrinsicEnergyDensity point) :
    margin ≤ data.intrinsicEnergyDensity point + data.momentumCovector point vector := by
  have hbound := data.abs_momentumCovector_apply_le point vector
  have hnorm : |data.momentumCovector point vector| ≤
      Real.sqrt (data.intrinsicMomentumNormSq point) := by
    exact hbound.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hunit (Real.sqrt_nonneg _))
  linarith [neg_abs_le (data.momentumCovector point vector)]

theorem exists_uniform_traceShift_null_energy_margin (data : SmoothInitialData M)
    {region : Set M} (hcompact : IsCompact region)
    (hstrict : ∀ point ∈ region,
      Real.sqrt (data.intrinsicMomentumNormSq point) < data.intrinsicEnergyDensity point) :
    ∃ threshold > 0, ∃ margin > 0, ∀ (sign : HorizonSign) (shift : ℝ), |shift| < threshold →
      ∀ point ∈ region, ∀ vector : SpatialTangent point,
        data.tangentNorm point vector ≤ 1 →
        margin ≤ (data.traceShift sign shift).intrinsicEnergyDensity point +
          (data.traceShift sign shift).momentumCovector point vector := by
  obtain ⟨threshold, hthreshold, margin, hmargin, hbound⟩ :=
    data.exists_uniform_traceShift_energy_margin hcompact hstrict
  refine ⟨threshold, hthreshold, margin, hmargin, ?_⟩
  intro sign shift hshift point hpoint vector hunit
  exact (data.traceShift sign shift).null_energy_ge_margin point vector margin hunit
    (hbound sign shift hshift point hpoint)

end

end JSPPenrose.SmoothInitialData
