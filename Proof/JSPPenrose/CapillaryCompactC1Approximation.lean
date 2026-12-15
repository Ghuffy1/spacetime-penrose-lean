module

public import JSPPenrose.LocalManifoldC1Approximation
public import JSPPenrose.ManifoldLocalizationEnergy
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth approximation on a compact manifold region with the metric first derivative controlled. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

private theorem gradient_sub_of_C1 (data : SmoothInitialData M)
    {first second : M → ℝ} (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 second) (point : M) :
    data.gradient (first - second) point = data.gradient first point - data.gradient second point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  unfold SmoothInitialData.gradient
  rw [mvfderiv_sub (hfirst.mdifferentiableAt one_ne_zero) (hsecond.mdifferentiableAt one_ne_zero), map_sub]

theorem exists_smooth_metric_C1_approximation_on_compact_set [SigmaCompactSpace M] [LocallyCompactSpace M]
    (data : SmoothInitialData M) (region : Set M) (hregion : IsCompact region)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function)
    {error : ℝ} (herror : 0 < error) :
    ∃ smooth : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ smooth ∧
      ∀ point ∈ region, |smooth point - function point| +
        data.tangentNorm point (data.gradient smooth point - data.gradient function point) ≤ error := by
  classical
  obtain ⟨compact,hcompact,buffer⟩ := exists_compact_superset hregion
  choose neighborhood hopen hmember hlocal using exists_local_manifold_C1_approximation data function hfunction
  obtain ⟨indices, hcover⟩ := hcompact.elim_finite_subcover neighborhood hopen
    (fun point _ => mem_iUnion.mpr ⟨point, hmember point⟩)
  let Index := {point : M // point ∈ indices}
  have hfiniteCover : compact ⊆ ⋃ index : Index, neighborhood index.val := by
    intro point hpoint
    obtain ⟨index, hindex, hvalue⟩ := mem_iUnion₂.mp (hcover hpoint)
    exact mem_iUnion.mpr ⟨⟨index, hindex⟩, hvalue⟩
  obtain ⟨partition, hsubordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓡∂ 3) hcompact.isClosed (fun index : Index => neighborhood index.val)
      (fun index => hopen index.val) hfiniteCover
  have hweightBound (index : Index) : ∃ bound ≥ (0 : ℝ),
      ∀ point ∈ compact, data.tangentNorm point (data.gradient (partition index) point) ≤ bound := by
    obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn
      (data.gradientNorm_continuous (partition index) (partition index).contMDiff).continuousOn
    refine ⟨max bound 0, le_max_right _ _, ?_⟩
    intro point hpoint
    have h := hbound point hpoint
    rw [Real.norm_eq_abs, abs_of_nonneg (data.tangentNorm_nonneg _ _)] at h
    exact h.trans (le_max_left _ _)
  choose weightBound hweightNonnegative hweight using hweightBound
  let constant := 1 + ∑ index : Index, (2 + weightBound index)
  have hconstant : 0 < constant := by
    dsimp only [constant]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => by linarith only [hweightNonnegative i])
  let tolerance := error / constant
  have htolerance : 0 < tolerance := div_pos herror hconstant
  choose localSmooth hsmooth hclose using fun index : Index => hlocal index.val tolerance htolerance
  let smooth := fun point => ∑ index : Index, partition index point * localSmooth index point
  let localError := fun index : Index => fun point =>
    partition index point * (localSmooth index point - function point)
  have hsmoothGlobal (index : Index) :
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun point => partition index point * localSmooth index point) := by
    simpa only [smul_eq_mul] using partition.contMDiff_smul (i := index)
      (fun point hpoint => (hsmooth index).contMDiffAt ((hopen index.val).mem_nhds (hsubordinate index hpoint)))
  have herrorGlobal (index : Index) :
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (localError index) := by
    have regular := partition.contMDiff_smul (n := 1) (i := index)
      (g := fun p => localSmooth index p - function p)
      (fun point hpoint => by
        have hlocal : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (localSmooth index) point :=
          ((hsmooth index).contMDiffAt
            ((hopen index.val).mem_nhds (hsubordinate index hpoint))).of_le (by simp)
        exact hlocal.sub (hfunction point))
    convert! regular using 1
  have hglobal : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ smooth :=
    ContMDiff.sum (fun index _ => hsmoothGlobal index)
  have herrorSum : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (fun point => ∑ index : Index, localError index point) :=
    ContMDiff.sum (fun index _ => herrorGlobal index)
  have hequal : EqOn (smooth - function) (fun point => ∑ index : Index, localError index point) compact := by
    intro point hpoint
    have hsum : ∑ index : Index, partition index point = 1 := by
      have hf := partition.sum_eq_one hpoint
      rw [finsum_eq_sum_of_fintype] at hf
      exact hf
    simp only [Pi.sub_apply, smooth, localError, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  refine ⟨smooth, hglobal, ?_⟩
  intro point hinRegion
  have hpoint : point ∈ compact := interior_subset (buffer hinRegion)
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hterm (index : Index) :
      |localError index point| + data.tangentNorm point (data.gradient (localError index) point) ≤
        (2 + weightBound index) * tolerance := by
    by_cases hin : point ∈ neighborhood index.val
    · have hregular := (hsmooth index).contMDiffAt ((hopen index.val).mem_nhds hin)
      have hlocalClose := hclose index point hin
      have hvalueClose : |localSmooth index point - function point| ≤ tolerance :=
        (le_add_of_nonneg_right (data.tangentNorm_nonneg _ _)).trans hlocalClose
      have hgradientClose : data.tangentNorm point
          (data.gradient (localSmooth index) point - data.gradient function point) ≤ tolerance :=
        (le_add_of_nonneg_left (abs_nonneg _)).trans hlocalClose
      have hweightAbs : |partition index point| ≤ 1 := by
        rw [abs_of_nonneg (partition.nonneg index point)]
        exact partition.le_one index point
      have hvalueTerm : |localError index point| ≤ tolerance := by
        dsimp only [localError]
        rw [abs_mul]
        exact (mul_le_mul hweightAbs hvalueClose (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hgradientTerm : data.tangentNorm point (data.gradient (localError index) point) ≤
          tolerance + tolerance * weightBound index := by
        dsimp only [localError]
        rw [data.gradient_product_at _ _ point
          ((partition index).contMDiff.mdifferentiableAt (by simp))
          (((hregular.of_le (by simp)).sub (hfunction point)).mdifferentiableAt (by simp))]
        have hdifference : data.gradient (fun other => localSmooth index other - function other) point =
            data.gradient (localSmooth index) point - data.gradient function point := by
          unfold SmoothInitialData.gradient
          rw [mvfderiv_fun_sub ((hregular.of_le (by simp)).mdifferentiableAt one_ne_zero)
            ((hfunction point).mdifferentiableAt one_ne_zero), map_sub]
        rw [hdifference, data.tangentNorm_eq_bundle_norm]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        apply add_le_add
        · exact (mul_le_mul hweightAbs (by simpa only [data.tangentNorm_eq_bundle_norm] using hgradientClose)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        · exact mul_le_mul hvalueClose (by simpa only [data.tangentNorm_eq_bundle_norm] using hweight index point hpoint)
            (norm_nonneg _) htolerance.le
      nlinarith [hvalueTerm, hgradientTerm]
    · have hout : point ∉ tsupport (partition index) := fun h => hin (hsubordinate index h)
      have hzero : localError index =ᶠ[𝓝 point] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hout] with other hother
        simp only [localError, hother, zero_mul, Pi.zero_apply]
      have hgradientZero : data.gradient (localError index) point = 0 := by
        rw [data.gradient_eq_of_eventuallyEq hzero]
        unfold SmoothInitialData.gradient
        simp only [mvfderiv_zero, map_zero]
      rw [hzero.self_of_nhds, Pi.zero_apply, abs_zero, hgradientZero, data.tangentNorm_zero, zero_add]
      exact mul_nonneg (by linarith only [hweightNonnegative index]) htolerance.le
  have hgradientEqual : data.gradient smooth point - data.gradient function point =
      ∑ index : Index, data.gradient (localError index) point := by
    rw [← gradient_sub_of_C1 data (hglobal.of_le (by simp)) hfunction]
    have hagree : data.gradient (smooth - function) point =
        data.gradient (fun point => ∑ index : Index, localError index point) point := by
      exact data.gradient_eq_of_eventuallyEq
        (Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp (buffer hinRegion)) hequal)
    rw [hagree]
    exact data.gradient_finite_sum_at _ point (fun index => (herrorGlobal index).mdifferentiableAt one_ne_zero)
  calc
    |smooth point - function point| + data.tangentNorm point
        (data.gradient smooth point - data.gradient function point) ≤
        (∑ index : Index, |localError index point|) +
          ∑ index : Index, data.tangentNorm point (data.gradient (localError index) point) := by
      apply add_le_add
      · change |(smooth - function) point| ≤ _
        rw [hequal hpoint]
        exact Finset.abs_sum_le_sum_abs _ _
      · rw [hgradientEqual]
        simp only [data.tangentNorm_eq_bundle_norm]
        exact norm_sum_le _ _
    _ = ∑ index : Index, (|localError index point| +
        data.tangentNorm point (data.gradient (localError index) point)) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ index : Index, (2 + weightBound index) * tolerance := Finset.sum_le_sum (fun index _ => hterm index)
    _ = (∑ index : Index, (2 + weightBound index)) * tolerance := by rw [Finset.sum_mul]
    _ ≤ constant * tolerance := mul_le_mul_of_nonneg_right (by dsimp only [constant]; linarith) htolerance.le
    _ = error := by dsimp only [tolerance]; exact mul_div_cancel₀ _ hconstant.ne'

end

end JSPPenrose
