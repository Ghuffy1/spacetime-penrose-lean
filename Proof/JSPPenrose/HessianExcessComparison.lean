module

public import JSPPenrose.ConstantComparisonResidual
public import JSPPenrose.ConstantHarmonicHessianHolder

/-!
L2 comparison of Hessian excesses under subtraction of a smooth scalar
correction. The estimates keep their numerical factor two explicit.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

theorem hessianExcessSquare_sub_le
    (function correction : SpatialPoint → ℝ) (reference : CovariantTensor) (point : SpatialPoint)
    (hfunction : ContDiffAt ℝ 2 function point) (hcorrection : ContDiffAt ℝ 2 correction point) :
    hessianExcessSquare (fun other => function other - correction other) reference point ≤
      2 * hessianExcessSquare function reference point + 2 * hessianSquare correction point := by
  have hentry (row column : SpatialIndex) :
      (partialD row (partialD column (fun other => function other - correction other)) point -
        reference row column) ^ 2 ≤
      2 * (partialD row (partialD column function) point - reference row column) ^ 2 +
        2 * (partialD row (partialD column correction) point) ^ 2 := by
    rw [second_partial_sub_at hfunction hcorrection]
    nlinarith only [sq_nonneg (partialD row (partialD column function) point - reference row column +
      partialD row (partialD column correction) point)]
  have hsum := Finset.sum_le_sum fun row (_ : row ∈ (Finset.univ : Finset SpatialIndex)) =>
    Finset.sum_le_sum fun column (_ : column ∈ (Finset.univ : Finset SpatialIndex)) => hentry row column
  simpa only [hessianExcessSquare, hessianSquare, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

theorem hessianExcessSquare_le_sub
    (function correction : SpatialPoint → ℝ) (reference : CovariantTensor) (point : SpatialPoint)
    (hfunction : ContDiffAt ℝ 2 function point) (hcorrection : ContDiffAt ℝ 2 correction point) :
    hessianExcessSquare function reference point ≤
      2 * hessianExcessSquare (fun other => function other - correction other) reference point +
        2 * hessianSquare correction point := by
  have hentry (row column : SpatialIndex) :
      (partialD row (partialD column function) point - reference row column) ^ 2 ≤
      2 * (partialD row (partialD column (fun other => function other - correction other)) point -
        reference row column) ^ 2 +
        2 * (partialD row (partialD column correction) point) ^ 2 := by
    rw [second_partial_sub_at hfunction hcorrection]
    nlinarith only [sq_nonneg (partialD row (partialD column function) point - reference row column -
      2 * partialD row (partialD column correction) point)]
  have hsum := Finset.sum_le_sum fun row (_ : row ∈ (Finset.univ : Finset SpatialIndex)) =>
    Finset.sum_le_sum fun column (_ : column ∈ (Finset.univ : Finset SpatialIndex)) => hentry row column
  simpa only [hessianExcessSquare, hessianSquare, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

theorem hessianExcessSquare_continuousOn_of_smooth
    (function : SpatialPoint → ℝ) (reference : CovariantTensor) (region : Set SpatialPoint)
    (hfunction : ∀ point ∈ region, ContDiffAt ℝ (⊤ : ℕ∞) function point) :
    ContinuousOn (hessianExcessSquare function reference) region := by
  apply continuousOn_finsetSum
  intro row _
  apply continuousOn_finsetSum
  intro column _
  intro point hpoint
  have hfirst : ContDiffAt ℝ (⊤ : ℕ∞) (partialD column function) point :=
    ((hfunction point hpoint).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      (contDiffAt_const (c := spatialDirection column))
  have hsecond : ContDiffAt ℝ (⊤ : ℕ∞) (partialD row (partialD column function)) point :=
    (hfirst.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      (contDiffAt_const (c := spatialDirection row))
  exact ((hsecond.sub contDiffAt_const).continuousAt.pow 2).continuousWithinAt

theorem hessianSquare_continuousOn_of_smooth
    (function : SpatialPoint → ℝ) (region : Set SpatialPoint)
    (hfunction : ∀ point ∈ region, ContDiffAt ℝ (⊤ : ℕ∞) function point) :
    ContinuousOn (hessianSquare function) region := by
  have hzero : hessianExcessSquare function (0 : CovariantTensor) = hessianSquare function := by
    funext point
    simp only [hessianExcessSquare, Matrix.zero_apply, sub_zero, hessianSquare]
  rw [← hzero]
  exact hessianExcessSquare_continuousOn_of_smooth function 0 region hfunction

theorem integral_hessianExcessSquare_sub_le
    (function correction : SpatialPoint → ℝ) (reference : CovariantTensor)
    (region : Set SpatialPoint) (hcompact : IsCompact region) (hmeasurable : MeasurableSet region)
    (hfunction : ∀ point ∈ region, ContDiffAt ℝ (⊤ : ℕ∞) function point)
    (hcorrection : ∀ point ∈ region, ContDiffAt ℝ (⊤ : ℕ∞) correction point) :
    (∫ point in region, hessianExcessSquare (fun other => function other - correction other) reference point) ≤
      2 * (∫ point in region, hessianExcessSquare function reference point) +
        2 * (∫ point in region, hessianSquare correction point) := by
  have hleft : IntegrableOn
      (hessianExcessSquare (fun other => function other - correction other) reference) region volume :=
    (hessianExcessSquare_continuousOn_of_smooth
      (fun other => function other - correction other) reference region
      (fun point hpoint => (hfunction point hpoint).sub (hcorrection point hpoint))).integrableOn_compact
        (μ := volume) hcompact
  have hfirst : IntegrableOn (hessianExcessSquare function reference) region volume :=
    (hessianExcessSquare_continuousOn_of_smooth function reference region hfunction).integrableOn_compact
      (μ := volume) hcompact
  have hsecond : IntegrableOn (hessianSquare correction) region volume :=
    (hessianSquare_continuousOn_of_smooth correction region hcorrection).integrableOn_compact
      (μ := volume) hcompact
  have hbound := setIntegral_mono_on hleft ((hfirst.const_mul 2).add (hsecond.const_mul 2)) hmeasurable
    (fun point hpoint => hessianExcessSquare_sub_le function correction reference point
      ((hfunction point hpoint).of_le (by simp)) ((hcorrection point hpoint).of_le (by simp)))
  change (∫ point in region, hessianExcessSquare (fun other => function other - correction other) reference point) ≤
    ∫ point in region, ((fun point : SpatialPoint => 2 * hessianExcessSquare function reference point) +
      (fun point : SpatialPoint => 2 * hessianSquare correction point) : SpatialPoint → ℝ) point at hbound
  rw [integral_add' (hfirst.const_mul 2) (hsecond.const_mul 2)] at hbound
  simpa only [integral_const_mul] using hbound

theorem integral_hessianExcessSquare_le_sub
    (function correction : SpatialPoint → ℝ) (reference : CovariantTensor)
    (region : Set SpatialPoint) (hcompact : IsCompact region) (hmeasurable : MeasurableSet region)
    (hfunction : ∀ point ∈ region, ContDiffAt ℝ (⊤ : ℕ∞) function point)
    (hcorrection : ∀ point ∈ region, ContDiffAt ℝ (⊤ : ℕ∞) correction point) :
    (∫ point in region, hessianExcessSquare function reference point) ≤
      2 * (∫ point in region, hessianExcessSquare (fun other => function other - correction other) reference point) +
        2 * (∫ point in region, hessianSquare correction point) := by
  have hleft : IntegrableOn (hessianExcessSquare function reference) region volume :=
    (hessianExcessSquare_continuousOn_of_smooth function reference region hfunction).integrableOn_compact
      (μ := volume) hcompact
  have hfirst : IntegrableOn
      (hessianExcessSquare (fun other => function other - correction other) reference) region volume :=
    (hessianExcessSquare_continuousOn_of_smooth
      (fun other => function other - correction other) reference region
      (fun point hpoint => (hfunction point hpoint).sub (hcorrection point hpoint))).integrableOn_compact
        (μ := volume) hcompact
  have hsecond : IntegrableOn (hessianSquare correction) region volume :=
    (hessianSquare_continuousOn_of_smooth correction region hcorrection).integrableOn_compact
      (μ := volume) hcompact
  have hbound := setIntegral_mono_on hleft ((hfirst.const_mul 2).add (hsecond.const_mul 2)) hmeasurable
    (fun point hpoint => hessianExcessSquare_le_sub function correction reference point
      ((hfunction point hpoint).of_le (by simp)) ((hcorrection point hpoint).of_le (by simp)))
  change (∫ point in region, hessianExcessSquare function reference point) ≤
    ∫ point in region,
      ((fun point : SpatialPoint => 2 * hessianExcessSquare (fun other => function other - correction other) reference point) +
        (fun point : SpatialPoint => 2 * hessianSquare correction point) : SpatialPoint → ℝ) point at hbound
  rw [integral_add' (hfirst.const_mul 2) (hsecond.const_mul 2)] at hbound
  simpa only [integral_const_mul] using hbound

end

end JSPPenrose.CompactFlatHessian
