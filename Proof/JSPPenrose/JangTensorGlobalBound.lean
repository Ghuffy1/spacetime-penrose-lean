module

public import JSPPenrose.CompactTensorBounds
public import JSPPenrose.JangTensorContraction
public import Mathlib.Tactic.Ring

/-!
The graph contraction of a fixed symmetric tensor is uniformly bounded
in the graph slope. Compact smooth initial data give the required tensor
constant directly, including the mixed pairings used by the source map.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.Jang

noncomputable section

open scoped BigOperators RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem symmetricTensor_pair_bound (tensor : V →L[ℝ] V →L[ℝ] ℝ)
    (hsymmetric : ∀ first second, tensor first second = tensor second first)
    (bound : ℝ) (hbound : ∀ vector, |tensor vector vector| ≤ bound * ‖vector‖ ^ 2)
    (first second : V) : |tensor first second| ≤ bound * ‖first‖ * ‖second‖ := by
  by_cases hfirst : first = 0
  · simp only [hfirst, map_zero, ContinuousLinearMap.zero_apply, abs_zero, norm_zero, mul_zero, zero_mul, le_refl]
  by_cases hsecond : second = 0
  · simp only [hsecond, map_zero, abs_zero, norm_zero, mul_zero, le_refl]
  let unitFirst := ‖first‖⁻¹ • first
  let unitSecond := ‖second‖⁻¹ • second
  have hfirstNorm : 0 < ‖first‖ := norm_pos_iff.mpr hfirst
  have hsecondNorm : 0 < ‖second‖ := norm_pos_iff.mpr hsecond
  have hunitFirst : ‖unitFirst‖ = 1 := by
    dsimp only [unitFirst]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hfirstNorm),
      inv_mul_cancel₀ hfirstNorm.ne']
  have hunitSecond : ‖unitSecond‖ = 1 := by
    dsimp only [unitSecond]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsecondNorm),
      inv_mul_cancel₀ hsecondNorm.ne']
  have hpolarization : 4 * tensor unitFirst unitSecond =
      tensor (unitFirst + unitSecond) (unitFirst + unitSecond) -
        tensor (unitFirst - unitSecond) (unitFirst - unitSecond) := by
    simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      hsymmetric unitSecond unitFirst] <;> ring
  have habsolute : 4 * |tensor unitFirst unitSecond| ≤
      |tensor (unitFirst + unitSecond) (unitFirst + unitSecond)| +
        |tensor (unitFirst - unitSecond) (unitFirst - unitSecond)| := by
    calc
      _ = |4 * tensor unitFirst unitSecond| := by rw [abs_mul]; norm_num
      _ = |tensor (unitFirst + unitSecond) (unitFirst + unitSecond) -
          tensor (unitFirst - unitSecond) (unitFirst - unitSecond)| := by rw [hpolarization]
      _ ≤ _ := abs_sub _ _
  have hsum := add_le_add (hbound (unitFirst + unitSecond)) (hbound (unitFirst - unitSecond))
  rw [norm_add_sq_real, norm_sub_sq_real, hunitFirst, hunitSecond] at hsum
  have hunitPair : |tensor unitFirst unitSecond| ≤ bound := by nlinarith
  have hrecoverFirst : first = ‖first‖ • unitFirst := by
    dsimp only [unitFirst]
    rw [smul_smul, mul_inv_cancel₀ hfirstNorm.ne', one_smul]
  have hrecoverSecond : second = ‖second‖ • unitSecond := by
    dsimp only [unitSecond]
    rw [smul_smul, mul_inv_cancel₀ hsecondNorm.ne', one_smul]
  have hscaled := mul_le_mul_of_nonneg_left hunitPair (mul_nonneg hfirstNorm.le hsecondNorm.le)
  calc
    |tensor first second| = ‖first‖ * ‖second‖ * |tensor unitFirst unitSecond| := by
      conv_lhs => rw [hrecoverFirst, hrecoverSecond]
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos hfirstNorm, abs_of_pos hsecondNorm] <;> ring
    _ ≤ ‖first‖ * ‖second‖ * bound := hscaled
    _ = bound * ‖first‖ * ‖second‖ := by ring

variable [FiniteDimensional ℝ V]

theorem graphTrace_abs_le (tensor : V →L[ℝ] V →L[ℝ] ℝ)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ vector, |tensor vector vector| ≤ bound * ‖vector‖ ^ 2)
    (gradient : V) :
    |graphTrace tensor gradient| ≤ (Module.finrank ℝ V + 1) * bound := by
  have htrace : |MetricContraction.trace tensor| ≤ Module.finrank ℝ V * bound := by
    rw [MetricContraction.trace_eq_sum tensor (stdOrthonormalBasis ℝ V)]
    calc
      _ ≤ ∑ index, |tensor (stdOrthonormalBasis ℝ V index) (stdOrthonormalBasis ℝ V index)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _index : Fin (Module.finrank ℝ V), bound := by
        apply Finset.sum_le_sum
        intro index _
        simpa only [OrthonormalBasis.norm_eq_one, one_pow, mul_one] using
          hbound (stdOrthonormalBasis ℝ V index)
      _ = Module.finrank ℝ V * bound := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcorrection : |tensor gradient gradient / graphWeight gradient ^ 2| ≤ bound := by
    rw [abs_div, abs_of_pos (pow_pos (graphWeight_pos gradient) 2)]
    apply (div_le_iff₀ (pow_pos (graphWeight_pos gradient) 2)).mpr
    exact (hbound gradient).trans (mul_le_mul_of_nonneg_left
      (by rw [graphWeight_sq]; linarith : ‖gradient‖ ^ 2 ≤ graphWeight gradient ^ 2) hboundNonnegative)
  change |MetricContraction.trace tensor - tensor gradient gradient / graphWeight gradient ^ 2| ≤ _
  exact (abs_sub _ _).trans (by
    have h := add_le_add htrace hcorrection
    nlinarith only [h])

end

end Jang

namespace SmoothInitialData

open Bundle FiberBundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_compact_tensor_pair_bound (data : SmoothInitialData M)
    (region : Set M) (hcompact : IsCompact region) :
    ∃ bound > (0 : ℝ), ∀ point ∈ region, ∀ first second : SpatialTangent point,
      |data.secondFundamentalForm point first second| ≤
        bound * data.tangentNorm point first * data.tangentNorm point second := by
  obtain ⟨bound, hpositive, hbound⟩ := data.exists_compact_bilinear_bound
    data.secondFundamentalForm region hcompact (by
      intro base
      let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
      let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
      have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
      have hbase := mem_baseSet_trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
      dsimp only
      intro first second
      exact (tensorEvaluation_smoothAt (data.tensor_smooth.contMDiffAt (x := base))
        (hframe.contMDiffAt trivialization.open_baseSet hbase first)
        (hframe.contMDiffAt trivialization.open_baseSet hbase second)).continuousAt)
  refine ⟨bound, hpositive, ?_⟩
  intro point hpoint first second
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  simpa only [data.tangentNorm_eq_bundle_norm] using Jang.symmetricTensor_pair_bound
    (data.secondFundamentalForm point) (data.tensor_symmetric point) bound
    (fun vector => by simpa only [data.tangentNorm_eq_bundle_norm] using hbound point hpoint vector) first second

end SmoothInitialData

end JSPPenrose
