module

public import JSPPenrose.CompactFrameBounds
public import JSPPenrose.ContractionRegularity

/-!
Smooth frame evaluations of a covariant tensor produce genuine metric
bounds on compact sets. The construction expands each vector in the
same local frame and uses the locally bounded coefficient functionals.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Set Topology
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_compact_bilinear_bound (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (region : Set M) (hcompact : IsCompact region)
    (hcontinuous : ∀ base : M,
      let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
      let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
      ∀ first second : SpatialIndex, ContinuousAt (fun other => tensor other
        (trivialization.localFrame basis first other) (trivialization.localFrame basis second other)) base) :
    ∃ bound > (0 : ℝ), ∀ point ∈ region, ∀ vector : SpatialTangent point,
      |tensor point vector vector| ≤ bound * data.tangentNorm point vector ^ 2 := by
  apply data.exists_uniform_homogeneous_bound_on_compact region hcompact 2
    (fun point vector => tensor point vector vector)
  intro base _
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  let frame := trivialization.localFrame basis
  let entries : M → ℝ := fun other => ∑ first : SpatialIndex, ∑ second : SpatialIndex,
    |tensor other (frame first other) (frame second other)|
  have hentries : ContinuousAt entries base := by
    apply tendsto_finsetSum
    intro first _
    apply tendsto_finsetSum
    intro second _
    exact (hcontinuous base first second).abs
  let entryBound := entries base + 1
  have hentryBound : 0 < entryBound := by
    have hnonnegative : 0 ≤ entries base :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [entryBound]
    linarith
  obtain ⟨coefficientBound, hcoefficientPositive, hcoefficients⟩ :=
    data.exists_local_frame_coefficient_bound base
  refine ⟨9 * entryBound * coefficientBound ^ 2, by positivity, ?_⟩
  filter_upwards [hcoefficients, hentries.eventually (gt_mem_nhds (by
    change entries base < entries base + 1
    linarith))] with point hpoint hentryPoint
  intro vector
  let coefficient := fun index : SpatialIndex =>
    trivialization.localFrameCoeff (𝓡∂ 3) basis index point vector
  have hexpand : vector = ∑ index : SpatialIndex, coefficient index • frame index point := by
    have h := trivialization.eq_sum_localFrameCoeff_smul (I := 𝓡∂ 3) (b := basis)
      (s := extend SpatialPoint vector) hpoint.1
    simpa only [extend_apply_self] using h
  have hentry (first second : SpatialIndex) :
      |tensor point (frame first point) (frame second point)| ≤ entryBound := by
    have hrow : |tensor point (frame first point) (frame second point)| ≤
        ∑ column : SpatialIndex, |tensor point (frame first point) (frame column point)| :=
      Finset.single_le_sum
        (f := fun column : SpatialIndex => |tensor point (frame first point) (frame column point)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ second)
    have hsum : (∑ column : SpatialIndex, |tensor point (frame first point) (frame column point)|) ≤
        entries point :=
      Finset.single_le_sum
        (f := fun row : SpatialIndex =>
          ∑ column : SpatialIndex, |tensor point (frame row point) (frame column point)|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ first)
    exact (hrow.trans hsum).trans hentryPoint.le
  have hterm (first second : SpatialIndex) :
      |coefficient first * coefficient second * tensor point (frame first point) (frame second point)| ≤
        (coefficientBound * data.tangentNorm point vector) *
          (coefficientBound * data.tangentNorm point vector) * entryBound := by
    simp only [abs_mul]
    exact mul_le_mul
      (mul_le_mul (hpoint.2 vector first) (hpoint.2 vector second)
        (abs_nonneg _) (mul_nonneg hcoefficientPositive.le (data.tangentNorm_nonneg _ _)))
      (hentry first second) (abs_nonneg _)
      (mul_nonneg (mul_nonneg hcoefficientPositive.le (data.tangentNorm_nonneg _ _))
        (mul_nonneg hcoefficientPositive.le (data.tangentNorm_nonneg _ _)))
  calc
    |tensor point vector vector| =
        |∑ first : SpatialIndex, ∑ second : SpatialIndex,
          coefficient first * coefficient second * tensor point (frame first point) (frame second point)| := by
      conv_lhs => rw [hexpand]
      simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      ring
    _ ≤ ∑ first : SpatialIndex, ∑ second : SpatialIndex,
        |coefficient first * coefficient second * tensor point (frame first point) (frame second point)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun first _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _first : SpatialIndex, ∑ _second : SpatialIndex,
        (coefficientBound * data.tangentNorm point vector) *
          (coefficientBound * data.tangentNorm point vector) * entryBound :=
      Finset.sum_le_sum fun first _ => Finset.sum_le_sum fun second _ => hterm first second
    _ = 9 * entryBound * coefficientBound ^ 2 * data.tangentNorm point vector ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end

end JSPPenrose.SmoothInitialData
