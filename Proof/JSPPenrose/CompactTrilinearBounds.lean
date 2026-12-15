module

public import JSPPenrose.CompactFrameBounds
public import JSPPenrose.ContractionRegularity

/-!
Continuous local frame entries of a covariant three-tensor give one
uniform cubic bound on every compact set.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Set Topology
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_compact_trilinear_bound (data : SmoothInitialData M)
    (tensor : (point : M) → SpatialTangent point →L[ℝ]
      SpatialTangent point →L[ℝ] SpatialTangent point →L[ℝ] ℝ)
    (region : Set M) (hcompact : IsCompact region)
    (hcontinuous : ∀ base : M,
      let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
      let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
      ∀ first second third : SpatialIndex, ContinuousAt (fun other => tensor other
        (trivialization.localFrame basis first other) (trivialization.localFrame basis second other)
        (trivialization.localFrame basis third other)) base) :
    ∃ bound > (0 : ℝ), ∀ point ∈ region, ∀ vector : SpatialTangent point,
      |tensor point vector vector vector| ≤ bound * data.tangentNorm point vector ^ 3 := by
  apply data.exists_uniform_homogeneous_bound_on_compact region hcompact 3
    (fun point vector => tensor point vector vector vector)
  intro base _
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  let frame := trivialization.localFrame basis
  let entries : M → ℝ := fun other => ∑ first : SpatialIndex, ∑ second : SpatialIndex, ∑ third : SpatialIndex,
    |tensor other (frame first other) (frame second other) (frame third other)|
  have hentries : ContinuousAt entries base := by
    apply tendsto_finsetSum
    intro first _
    apply tendsto_finsetSum
    intro second _
    apply tendsto_finsetSum
    intro third _
    exact (hcontinuous base first second third).abs
  let entryBound := entries base + 1
  have hentryBound : 0 < entryBound := by
    have hnonnegative : 0 ≤ entries base := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [entryBound]
    linarith
  obtain ⟨coefficientBound, hcoefficientPositive, hcoefficients⟩ :=
    data.exists_local_frame_coefficient_bound base
  refine ⟨27 * entryBound * coefficientBound ^ 3, by positivity, ?_⟩
  filter_upwards [hcoefficients, hentries.eventually (gt_mem_nhds (by
    change entries base < entries base + 1
    linarith))] with point hpoint hentryPoint
  intro vector
  let coefficient := fun index : SpatialIndex =>
    trivialization.localFrameCoeff (𝓡∂ 3) basis index point vector
  let scale := coefficientBound * data.tangentNorm point vector
  have hscale : 0 ≤ scale := mul_nonneg hcoefficientPositive.le (data.tangentNorm_nonneg _ _)
  have hexpand : vector = ∑ index : SpatialIndex, coefficient index • frame index point := by
    have h := trivialization.eq_sum_localFrameCoeff_smul (I := 𝓡∂ 3) (b := basis)
      (s := extend SpatialPoint vector) hpoint.1
    simpa only [extend_apply_self] using h
  have hentry (first second third : SpatialIndex) :
      |tensor point (frame first point) (frame second point) (frame third point)| ≤ entryBound := by
    have hthird : |tensor point (frame first point) (frame second point) (frame third point)| ≤
        ∑ index : SpatialIndex, |tensor point (frame first point) (frame second point) (frame index point)| :=
      Finset.single_le_sum
        (f := fun index : SpatialIndex =>
          |tensor point (frame first point) (frame second point) (frame index point)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ third)
    have hsecond : (∑ index : SpatialIndex,
        |tensor point (frame first point) (frame second point) (frame index point)|) ≤
        ∑ row : SpatialIndex, ∑ column : SpatialIndex,
          |tensor point (frame first point) (frame row point) (frame column point)| :=
      Finset.single_le_sum
        (f := fun row : SpatialIndex => ∑ column : SpatialIndex,
          |tensor point (frame first point) (frame row point) (frame column point)|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ second)
    have hfirst : (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          |tensor point (frame first point) (frame row point) (frame column point)|) ≤ entries point :=
      Finset.single_le_sum
        (f := fun index : SpatialIndex => ∑ row : SpatialIndex, ∑ column : SpatialIndex,
          |tensor point (frame index point) (frame row point) (frame column point)|)
        (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ first)
    exact ((hthird.trans hsecond).trans hfirst).trans hentryPoint.le
  have hterm (first second third : SpatialIndex) :
      |coefficient first * coefficient second * coefficient third *
        tensor point (frame first point) (frame second point) (frame third point)| ≤
          scale * scale * scale * entryBound := by
    simp only [abs_mul]
    exact mul_le_mul
      (mul_le_mul (mul_le_mul (hpoint.2 vector first) (hpoint.2 vector second) (abs_nonneg _) hscale)
        (hpoint.2 vector third) (abs_nonneg _) (mul_nonneg hscale hscale))
      (hentry first second third) (abs_nonneg _) (mul_nonneg (mul_nonneg hscale hscale) hscale)
  calc
    |tensor point vector vector vector| =
        |∑ first : SpatialIndex, ∑ second : SpatialIndex, ∑ third : SpatialIndex,
          coefficient first * coefficient second * coefficient third *
            tensor point (frame first point) (frame second point) (frame third point)| := by
      have hreverse (summand : SpatialIndex → SpatialIndex → SpatialIndex → ℝ) :
          (∑ first, ∑ second, ∑ third, summand first second third) =
            ∑ third, ∑ second, ∑ first, summand first second third := by
        calc
          _ = ∑ second, ∑ first, ∑ third, summand first second third := Finset.sum_comm
          _ = ∑ second, ∑ third, ∑ first, summand first second third :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = _ := Finset.sum_comm
      conv_lhs => rw [hexpand]
      simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      congr 1
      rw [hreverse]
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro third _
      ring
    _ ≤ ∑ first : SpatialIndex, ∑ second : SpatialIndex, ∑ third : SpatialIndex,
        |coefficient first * coefficient second * coefficient third *
          tensor point (frame first point) (frame second point) (frame third point)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun first _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun second _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _first : SpatialIndex, ∑ _second : SpatialIndex, ∑ _third : SpatialIndex,
        scale * scale * scale * entryBound :=
      Finset.sum_le_sum fun first _ => Finset.sum_le_sum fun second _ =>
        Finset.sum_le_sum fun third _ => hterm first second third
    _ = 27 * entryBound * coefficientBound ^ 3 * data.tangentNorm point vector ^ 3 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [scale]
      ring

end

end JSPPenrose.SmoothInitialData
